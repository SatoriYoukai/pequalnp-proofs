import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115432_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 128 - 1

def negD (d w : Nat) : Nat := (w ^^^ truthMask) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section runConstruction
variable {d y : Nat}

lemma Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
lemma Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
lemma Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
lemma Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

lemma Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end runConstruction

lemma mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

lemma nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

lemma keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

lemma run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

lemma zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 128) := by
  rw [truthMask, Nat.testBit_two_pow_sub_one]

lemma negD_const {d : Nat} (hd : d &&& truthMask = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

lemma binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

lemma binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

lemma avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

lemma avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

lemma negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

lemma andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

lemma orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

lemma pull_one {d Y k ws} (hd : d &&& truthMask = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

lemma pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

lemma reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& truthMask = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

lemma reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& truthMask = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

lemma runD_bits {d y s ws} (hd : d &&& truthMask = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : truthMask.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : truthMask.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

lemma runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

lemma getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

lemma coversP_ok {d T s : Nat} (hd : d &&& truthMask = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

lemma nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

lemma nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

lemma nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

lemma nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

lemma span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

lemma range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD truthMask (w.getD i 0) acc) truthMask
  | .or  => g.inputs.foldr (fun i acc => orD truthMask (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => truthMask | i :: _ => negD truthMask (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 128)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : truthMask.testBit r = true := by simp [truthMask_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 128)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

lemma execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach truthMask roots p bank →
      (∀ v ∈ w, Avail truthMask bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach truthMask roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail truthMask bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail truthMask bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach truthMask roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail truthMask bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD truthMask a truthMask &&& truthMask = a &&& truthMask := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD truthMask a 0 &&& truthMask = a &&& truthMask := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail truthMask (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD truthMask false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD truthMask true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases truthMask.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD truthMask (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def combineWords (hi lo : Nat) : Nat := (hi <<< 64) + lo

def roots : List Nat := [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 0)]
def target : Nat := (combineWords 17213015890105264832 17213015889532733632)
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (115, 6), (124, 6), (115, 11), (106, 11), (101, 85), (9, 73), (90, 122),
  (52, 53), (106, 110), (25, 27), (106, 122), (37, 45), (21, 53), (81, 85),
  (101, 103), (21, 85), (114, 122), (9, 41), (37, 53), (124, 73), (26, 27),
  (69, 73), (120, 122), (26, 30), (51, 53), (51, 58), (29, 73), (76, 77),
  (42, 41), (42, 58), (81, 89), (90, 58), (29, 11), (69, 85), (116, 85),
  (69, 7), (29, 41), (3, 11), (4, 6), (124, 53), (35, 41), (3, 7),
  (106, 107), (26, 11), (101, 70), (49, 53), (29, 85), (101, 77), (90, 70),
  (52, 54), (101, 53), (40, 41), (9, 11), (13, 45), (13, 77), (25, 89),
  (26, 58), (84, 85), (18, 6), (19, 11), (28, 14), (90, 27), (120, 58),
  (50, 58), (3, 6), (13, 41), (13, 73), (29, 53), (36, 6), (2, 6),
  (12, 14), (69, 77)
]

def wireBytes (word : Nat) : List Nat :=
  [word % 256, (word >>> 8) % 256, (word >>> 16) % 256, (word >>> 24) % 256,
   (word >>> 32) % 256, (word >>> 40) % 256, (word >>> 48) % 256, word >>> 56]

def wireGap : Nat → List Nat → Nat × List Nat
  | fuel + 1, b :: bs =>
    if b < 128 then (b, bs) else
      let (value, rest) := wireGap fuel bs
      (b - 128 + 128 * value, rest)
  | _, bs => (0, bs)

def readSuffix (codebook : Nat → Nat) : Nat → List Nat → List Nat × List Nat
  | 0, bs => ([], bs)
  | n + 1, bs =>
    let (code, tail) := wireGap 19 bs
    let value := codebook code
    let (suffix, rest) := readSuffix codebook n tail
    (value :: suffix, rest)

def readStates (codebook : Nat → Nat) : Nat → List Nat → List Nat → List (List Nat)
  | n + 1, prior, header :: bs =>
    let keptWires := prior.take (header / 16)
    let (suffix, rest) := readSuffix codebook (header % 16) bs
    let next := keptWires ++ suffix
    next :: readStates codebook n next rest
  | _, _, _ => []

def unpackStates (codebook : Nat → Nat) (n : Nat) (words : List Nat) : List (List Nat) :=
  readStates codebook n [] (words.flatMap wireBytes)

def stateLT : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | a :: xs, b :: ys => if a == b then stateLT xs ys else a < b
  | _, _ => false

inductive StateIndex
  | block (entries : List (List Nat))
  | branch (pivot : List Nat) (left right : StateIndex)

def StateIndex.entries : StateIndex → List (List Nat)
  | .block xs => xs
  | .branch _ left right => left.entries ++ right.entries

def StateIndex.lookup (xs : List Nat) : StateIndex → Bool
  | .block entries => entries.contains xs
  | .branch pivot left right => if stateLT xs pivot then left.lookup xs else right.lookup xs

lemma StateIndex.lookup_mem (xs : List Nat) (tree : StateIndex)
    (h : tree.lookup xs = true) : xs ∈ tree.entries := by
  induction tree with
  | block entries => exact List.contains_iff_mem.1 h
  | branch pivot left right ihLeft ihRight =>
    simp only [StateIndex.lookup] at h
    simp only [StateIndex.entries, List.mem_append]
    split at h
    · exact Or.inl (ihLeft h)
    · exact Or.inr (ihRight h)

def codebook (i : Nat) : Nat :=
  if i < 448 then
    if i < 224 then
      if i < 112 then
        if i < 48 then
          if i < 16 then
            ([(combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 12297829382473034410 12297829382473034410), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 0), (combineWords 18446744073709551615 18446744069414584320), (combineWords 18446744072277895850 18446744069414584320), (combineWords 12297829382473034410 0), (combineWords 18446744073709551615 14757395258967641292), (combineWords 18446462598732840960 18446462598732840960), (combineWords 12297829382473034410 12297829381900372104), (combineWords 18374966855136706560 18374966855136706560), (combineWords 12249977906276641280 12249977906276641280), (combineWords 12297828652328593920 12297828652328593920)] : List Nat).getD (i - 0) 0
          else
            if i < 32 then
              ([(combineWords 18446462603027742720 18446462598732840960), (combineWords 18374966857988876800 18374966857988876800), (combineWords 3689348814741910323 3689348814741910323), (combineWords 12297829382473034410 12297829379609722880), (combineWords 18446462601596108800 18446462601596108800), (combineWords 18446744072277895850 18446744072277895850), (combineWords 18446744073709551615 18446744072850558156), (combineWords 6148914691236517205 6148914691236517205), (combineWords 18442520853841248000 18442520853841248000), (combineWords 4294967295 4294967295), (combineWords 13889313184910721216 13889313184910721216), (combineWords 17361588498421825728 17361588498421825728), (combineWords 18442521884633399280 18442521884633399280), (combineWords 18446462602775101440 18446462602775101440), (combineWords 281470681808895 281470681808895), (combineWords 71777214294589695 71777214294589695)] : List Nat).getD (i - 16) 0
            else
              ([(combineWords 1085102592571150095 1085102592571150095), (combineWords 18446742978492890880 18446742978492890880), (combineWords 18446744073456906480 18446744073456906480), (combineWords 14757395255531667456 14757395255531667456), (combineWords 18374873400926579200 18374873400926579200), (combineWords 18446650245854003200 18446650245854003200), (combineWords 18446744072850558156 18446744072850558156), (combineWords 12295014589755599520 12295014589755599520), (combineWords 12297641735351828480 12297641735351828480), (combineWords 12297829379609722880 12297829379609722880), (combineWords 16927600444109941482 16927600444109941482), (combineWords 17361376567555522560 17361376567555522560), (combineWords 18374686483949813760 18374686483949813760), (combineWords 18442240478376099840 18442240478376099840), (combineWords 18446650250148948650 18446650250148948650), (combineWords 18446687779573189836 18446687779573189836)] : List Nat).getD (i - 32) 0
        else
          if i < 80 then
            if i < 64 then
              ([(combineWords 14754017507706719424 14754017507706719424), 18446744073709551615, (combineWords 14757170082422194176 14757170082422194176), (combineWords 16204198715729174752 16204198715729174752), (combineWords 17216961135462248174 17216961135462248174), (combineWords 18082228416801733360 18082228416801733360), (combineWords 18429010879589711808 18429010879589711808), (combineWords 18446462601596108800 18446462598732840960), (combineWords 18446649520004508160 18446649520004508160), (combineWords 18446674533894045888 18446674533894045888), (combineWords 17216698429492559872 17216698429492559872), (combineWords 18442521880339415040 18442521880339415040), (combineWords 18446727516610621680 18446727516610621680), (combineWords 17149969068787297792 17149969068787297792), (combineWords 17216961131453612032 17216961131453612032), (combineWords 18446744072648442048 18446744072648442048)] : List Nat).getD (i - 48) 0
            else
              ([(combineWords 18446744073709551615 12297829379609722880), (combineWords 17216961135462248174 14757395258967641292), (combineWords 18085043209519168250 18085043209519168250), (combineWords 18446744071705233544 18446744071705233544), (combineWords 9838263505978427528 9838263505978427528), (combineWords 18374966859414961920 0), (combineWords 18422537230001766400 18422537230001766400), (combineWords 18422818331321958400 18422818331321958400), (combineWords 18446612720724707464 18446612720724707464), (combineWords 18446742974197923840 18446742974197923840), (combineWords 14699973487531969536 14699973487531969536), (combineWords 18422818335611355050 18422818335611355050), (combineWords 18446462603027742720 0), (combineWords 18446744072277895850 18446744071705233544), (combineWords 18446744073456906480 18446744069414584320), (combineWords 11574427654092267680 11574427654092267680)] : List Nat).getD (i - 64) 0
          else
            if i < 96 then
              ([(combineWords 17216961135462248174 0), (combineWords 17361641477096079360 17361641477096079360), (combineWords 17361641481138401520 0), (combineWords 18229445395933298688 18229445395933298688), (combineWords 18374966859414961920 18374966858559310848), (combineWords 18432388630850633676 18432388630850633676), (combineWords 18442521884633399280 0), (combineWords 18446726485818470400 18446726485818470400), (combineWords 18446744070273577779 18446744069414584320), (combineWords 18446744073709551615 13889313184910721216), (combineWords 17294086455919964160 17294086455919964160), (combineWords 18229723555195321596 18229723555195321596), (combineWords 18446742978492890880 0), (combineWords 18446744072277895850 0), (combineWords 18446744073625336570 18446744069414584320), (combineWords 3689348814741910323 0)] : List Nat).getD (i - 80) 0
            else
              ([(combineWords 12297829382473034410 9838263505978427528), (combineWords 14757395258765525184 14757395258765525184), (combineWords 14757395258967641292 0), (combineWords 17361641481138401520 17361641480329937088), (combineWords 18422818335611355050 0), (combineWords 18446462603027742720 18446462602168762368), (combineWords 18446650250148948650 0), (combineWords 18446744069414584320 0), (combineWords 18446744073692839680 18446744073692839680), (combineWords 18446744073709486080 18446744073709486080), (combineWords 18446744073709551615 9838263505978427528), (combineWords 18446744073709551615 12297829382473034410), (combineWords 18446744073709551615 17361641481138401520), (combineWords 18446744073709551615 18374966859414961920), (combineWords 18446744073709551615 18446462598732840960), (combineWords 18446744073709551615 18446462603027742720)] : List Nat).getD (i - 96) 0
      else
        if i < 160 then
          if i < 128 then
            ([(combineWords 4294967295 0), (combineWords 12295013902560832000 12295013902560832000), (combineWords 18085043209519168250 0), (combineWords 18446744069414584320 14757395255531667456), (combineWords 18446744073709551615 6148914691236517205), (combineWords 18446744073709551615 17361641477096079360), (combineWords 18446744073709551615 18374966855136706560), (combineWords 6148914691236517205 18446744073709551615), (combineWords 18446649515709562880 18446649515709562880), (combineWords 18446744073709551615 14699973487531969536), (combineWords 18446744073709551615 14757170082422194176), (combineWords 18446744073709551615 14757395255531667456), 4294967295, 3689348814741910323, 12297829382473034410, (combineWords 9838263505978427528 0)] : List Nat).getD (i - 112) 0
          else
            if i < 144 then
              ([(combineWords 11574427654092267680 0), (combineWords 12249977906276641280 0), (combineWords 12297641735351828480 0), (combineWords 12297829379609722880 0), (combineWords 12297829382473034410 12297829382461893120), (combineWords 14757395258967641292 18446744073709551615), (combineWords 17207390840222969548 14757395258967641292), (combineWords 17216923606038006988 14757395258967641292), (combineWords 18082228416801733360 17361641481138401520), (combineWords 18085043209519168250 17361641481138401520), (combineWords 18374873399500515840 18374873399500515840), (combineWords 18374966857988876800 18374966857418442752), (combineWords 18374966859414961920 18374966855136706560), (combineWords 18422818335611355050 18374966859414961920), (combineWords 18442520849547264000 18442520849547264000), (combineWords 18446462601596108800 18446462601023455232)] : List Nat).getD (i - 128) 0
            else
              ([(combineWords 18446462602775101440 18446462598732840960), (combineWords 18446612720724707464 18446462603027742720), (combineWords 18446649520004508160 0), (combineWords 18446649520004508160 18446462603027742720), (combineWords 18446650248717314730 18446650248717314730), (combineWords 18446650250148948650 18446462603027742720), (combineWords 18446744069414584320 18446744073709551615), (combineWords 18446744073423220462 18446744072850558156), (combineWords 1431655765 4294967295), (combineWords 1085102592318504960 1085102592318504960), (combineWords 6148914689804861440 6148914689804861440), (combineWords 6148914689804861440 18446744069414584320), (combineWords 12295014589755599520 0), (combineWords 12297828652328593920 0), (combineWords 12297829381900372104 12297829381900372104), (combineWords 12297829382461893120 12297829382461893120)] : List Nat).getD (i - 144) 0
        else
          if i < 192 then
            if i < 176 then
              ([(combineWords 14699973484109365248 14699973484109365248), (combineWords 14757170078986272768 14757170078986272768), (combineWords 14757382013288497344 14757382013288497344), (combineWords 14757395257822316680 14757395257822316680), (combineWords 14757395258900269256 14757395258900269256), (combineWords 14757395258967641292 14757395255531667456), (combineWords 16927600444109941482 0), (combineWords 17149969067646429696 17149969067646429696), (combineWords 17207390840222969548 17207390840222969548), (combineWords 17216698428347252736 17216698428347252736), (combineWords 17216886075468458666 17216886075468458666), (combineWords 17216923606038006988 17216923606038006988), (combineWords 17216960989433360076 14757395258967641292), (combineWords 17216961134316923562 17216961134316923562), (combineWords 17361641481138401520 13889313184910721216), (combineWords 17361641481138401520 16204198715729174752)] : List Nat).getD (i - 160) 0
            else
              ([(combineWords 17361641481138401520 17361588498421825728), (combineWords 17361641481138401520 17361641477096079360), (combineWords 18082228416801733360 0), (combineWords 18229445395731185664 18229445395731185664), (combineWords 18229723550950883328 18229723550950883328), (combineWords 18229723554993205488 18229723554993205488), (combineWords 18374686479671623680 18374686479671623680), (combineWords 18374966857988876800 18374966855136706560), (combineWords 18374966859129744896 18374966858559310848), (combineWords 18374966859163299840 18374966859163299840), (combineWords 18374966859331074560 18374966859331074560), (combineWords 18374966859414961920 14699973487531969536), (combineWords 18374966859414961920 17149969068787297792), (combineWords 18374966859414961920 18374966857988876800), (combineWords 18422537228575703040 18422537228575703040), (combineWords 18422818334185269930 18422818334185269930)] : List Nat).getD (i - 176) 0
          else
            if i < 208 then
              ([(combineWords 18432388626559008768 18432388626559008768), (combineWords 18442240478124441600 18442240478124441600), (combineWords 18442505391707320560 18442505391707320560), (combineWords 18442520853841248000 0), (combineWords 18442521678474969024 18442521678474969024), (combineWords 18442521884381737200 18442521884381737200), (combineWords 18446462598749552640 18446462598749552640), (combineWords 18446462599591821312 18446462599591821312), (combineWords 18446462601427681280 18446462601427681280), (combineWords 18446462602943528960 18446462602943528960), (combineWords 18446462603027742720 14757170082422194176), (combineWords 18446462603027742720 17216698429492559872), (combineWords 18446462603027742720 18229445395933298688), (combineWords 18446462603027742720 18446462601596108800), (combineWords 18446462603027742720 18446462602775101440), (combineWords 18446462603027742720 18446462603011031040)] : List Nat).getD (i - 192) 0
            else
              ([(combineWords 18446462603027742720 18446462603027808255), (combineWords 18446687775278235648 18446687775278235648), (combineWords 18446727512315658240 18446727512315658240), (combineWords 18446727516357980400 18446727516357980400), (combineWords 18446742978492890880 18446742974197923840), (combineWords 18446744069414584320 17216961131453612032), (combineWords 18446744069414584320 18374966855136706560), (combineWords 18446744069414584320 18446462598732840960), (combineWords 18446744069414649855 18446744069414649855), (combineWords 18446744069431296255 18446744069431296255), (combineWords 18446744070273577779 18446744070273577779), (combineWords 18446744071705233544 18446744069414584320), (combineWords 18446744072109465760 18446744069414584320), (combineWords 18446744072109465760 18446744072109465760), (combineWords 18446744072266754560 18446744069414584320), (combineWords 18446744072266754560 18446744072266754560)] : List Nat).getD (i - 208) 0
    else
      if i < 336 then
        if i < 272 then
          if i < 240 then
            ([(combineWords 18446744072277240480 18446744069414584320), (combineWords 18446744072277852160 18446744069414584320), (combineWords 18446744072277852160 18446744072277852160), (combineWords 18446744072277895680 18446744069414584320), (combineWords 18446744073355848426 18446744069414584320), (combineWords 18446744073441177600 18446744073441177600), (combineWords 18446744073456844800 18446744073456844800), (combineWords 18446744073456906480 18446744072648442048), (combineWords 18446744073624681200 18446744069414584320), (combineWords 18446744073625336570 18446744073625336570), (combineWords 18446744073709551615 14754017507706719424), (combineWords 18446744073709551615 17216961131453612032), (combineWords 18446744073709551615 17216961135462248174), (combineWords 18446744073709551615 18229723555195321596), (combineWords 18446744073709551615 18422818331321958400), (combineWords 18446744073709551615 18432388630850633676)] : List Nat).getD (i - 224) 0
          else
            if i < 256 then
              ([(combineWords 18446744073709551615 18442521880339415040), (combineWords 18446744073709551615 18446650245854003200), (combineWords 18446744073709551615 18446687779573189836), (combineWords 18446744073709551615 18446742974197923840), (combineWords 18446744073709551615 18446744071705233544), (combineWords 18446744073709551615 18446744072277895850), (combineWords 18446744073709551615 18446744072648442048), (combineWords 18446744073709551615 18446744073456906480), (combineWords 18446744073709551615 18446744073692839680), (combineWords 18446744073709551615 18446744073709486080), 281470681808895, 71777214294589695, 1085102592571150095, 6148914691236517205, 14757395258967641292, 17361641481138401520] : List Nat).getD (i - 240) 0
            else
              ([18374966859414961920, 18446462603027742720, 18446744069414584320, (combineWords 65535 65535), (combineWords 16711935 16711935), (combineWords 252645135 252645135), (combineWords 858993459 0), (combineWords 858993459 858993459), (combineWords 1431655765 1431655765), (combineWords 2863311530 0), (combineWords 2863311530 2863311530), (combineWords 3435973836 3435973836), (combineWords 4042322160 4042322160), (combineWords 4278255360 4278255360), (combineWords 4294901760 4294901760), (combineWords 4294967295 3435973836)] : List Nat).getD (i - 256) 0
        else
          if i < 304 then
            if i < 288 then
              ([(combineWords 4294967295 18446744073709551615), (combineWords 1095216660735 1095216660735), (combineWords 16557098929935 16557098929935), (combineWords 56294136361779 56294136361779), (combineWords 93823560602965 93823560602965), (combineWords 187647121205930 187647121205930), (combineWords 225176545447116 225176545447116), (combineWords 264913582878960 264913582878960), (combineWords 280375465148160 280375465148160), (combineWords 281470681743360 281470681743360), (combineWords 281470681808895 0), (combineWords 281470681808895 18446744073709551615), (combineWords 281474976710655 0), (combineWords 281474976710655 281474976710655), (combineWords 4222189076152335 4222189076152335), (combineWords 14355442858917939 14355442858917939)] : List Nat).getD (i - 272) 0
            else
              ([(combineWords 23925738098196565 23925738098196565), (combineWords 47851476196393130 47851476196393130), (combineWords 57421771435671756 57421771435671756), (combineWords 67555025218437360 67555025218437360), (combineWords 71776119077928960 71776119077928960), (combineWords 71777214277877760 71777214277877760), (combineWords 71777214294589695 0), (combineWords 71777214294589695 18446744073709551615), (combineWords 71777218572845055 0), (combineWords 71777218572845055 71777218572845055), (combineWords 72057589759737855 72057589759737855), (combineWords 217020518514230019 217020518514230019), (combineWords 361700864190383365 361700864190383365), (combineWords 723401728380766730 723401728380766730), (combineWords 868082074056920076 868082074056920076), (combineWords 1080880403494997760 1080880403494997760)] : List Nat).getD (i - 288) 0
          else
            if i < 320 then
              ([(combineWords 1081144286285725440 1081144286285725440), (combineWords 1085086035472220160 1085086035472220160), (combineWords 1085102592318504960 18446744069414584320), (combineWords 1085102592571150095 0), (combineWords 1085102592571150095 18446744073709551615), (combineWords 1085102596613472255 0), (combineWords 1085102596613472255 1085102596613472255), (combineWords 1085367506154029055 1085367506154029055), (combineWords 1152640029898506240 1152640029898506240), (combineWords 1152657617789587455 1152657617789587455), (combineWords 1229782938247303441 1229782938247303441), (combineWords 2459565876494606882 0), (combineWords 2459565876494606882 2459565876494606882), (combineWords 3038287259199220266 3038287259199220266), (combineWords 3472328296227680304 3472328296227680304), (combineWords 3674993371882992384 3674993371882992384)] : List Nat).getD (i - 304) 0
            else
              ([(combineWords 3689292520605548544 3689292520605548544), (combineWords 3689348813882916864 3689348813882916864), (combineWords 3689348814741910323 3689348813882916864), (combineWords 3689348814741910323 18446744073709551615), (combineWords 3689348818177884159 0), (combineWords 3689348818177884159 3689348818177884159), (combineWords 3689573991287357439 0), (combineWords 3689573991287357439 3689573991287357439), (combineWords 3746770586177582079 0), (combineWords 3746770586177582079 3746770586177582079), (combineWords 4539697694678990592 4539697694678990592), (combineWords 4557361348983324672 4557361348983324672), (combineWords 4557430887737720832 4557430887737720832), (combineWords 4557430888798830399 0), (combineWords 4557430888798830399 4557430888798830399), (combineWords 4919131752989213764 4919131752989213764)] : List Nat).getD (i - 320) 0
      else
        if i < 384 then
          if i < 352 then
            ([(combineWords 5787213827046133840 5787213827046133840), (combineWords 5832250510525092080 5832250510525092080), (combineWords 6124988953138320640 6124988953138320640), (combineWords 6148820867675914240 6148820867675914240), (combineWords 6148914691236517205 0), (combineWords 6148914694099828735 0), (combineWords 6148914694099828735 6148914694099828735), (combineWords 6149102338357723135 6149102338357723135), (combineWords 6196671613727866880 6196671613727866880), (combineWords 6196766167432910335 6196766167432910335), (combineWords 6872316419617283935 6872316419617283935), (combineWords 8608349214746279936 8608349214746279936), (combineWords 8608480565726806016 8608480565726806016), (combineWords 8608480567731124087 0), (combineWords 8608480567731124087 8608480567731124087), (combineWords 9259542123273814144 9259542123273814144)] : List Nat).getD (i - 336) 0
          else
            if i < 368 then
              ([(combineWords 9799982325021313024 9799982325021313024), (combineWords 9838113388281462784 9838113388281462784), (combineWords 9838263503687778304 9838263503687778304), (combineWords 11529390970613309440 11529390970613309440), (combineWords 11574251045037015040 11574251045037015040), (combineWords 11574427651397386240 11574427651397386240), (combineWords 12153149036796881064 12153149036796881064), (combineWords 12249790989299875840 12249790989299875840), (combineWords 12249977903424471040 12249977903424471040), (combineWords 12259548201515919906 12259548201515919906), (combineWords 12288259087233755784 12288259087233755784), (combineWords 12297266423929547432 12297266423929547432), (combineWords 12297641732488560640 12297641732488560640), (combineWords 12297791853048793224 12297791853048793224), (combineWords 12297818344407081120 12297818344407081120), (combineWords 12297829236444146312 12297829236444146312)] : List Nat).getD (i - 352) 0
            else
              ([(combineWords 12297829339523361440 12297829339523361440), (combineWords 12297829382304604320 12297829382304604320), (combineWords 12297829382472379040 12297829382472379040), (combineWords 12297829382472990720 12297829382472990720), (combineWords 12297829382473034240 12297829382473034240), (combineWords 12297829382473034410 9259542123273814144), (combineWords 12297829382473034410 9799982325021313024), (combineWords 12297829382473034410 9838113388281462784), (combineWords 12297829382473034410 9838263503687778304), (combineWords 12297829382473034410 11574427651397386240), (combineWords 12297829382473034410 11574427654092267680), (combineWords 12297829382473034410 12249977903424471040), (combineWords 12297829382473034410 12249977906276641280), (combineWords 12297829382473034410 12295014589755599520), (combineWords 12297829382473034410 12297641732488560640), (combineWords 12297829382473034410 12297641735351828480)] : List Nat).getD (i - 368) 0
        else
          if i < 416 then
            if i < 400 then
              ([(combineWords 12297829382473034410 12297828652328593920), (combineWords 12297829382473034410 12297829381891459072), (combineWords 12297829382473034410 18446744073709551615), (combineWords 12297829383904690175 0), (combineWords 12297829383904690175 12297829383904690175), (combineWords 12297829747545254655 12297829747545254655), (combineWords 12297923206033637375 0), (combineWords 12297923206033637375 12297923206033637375), (combineWords 12299236778831751855 12299236778831751855), (combineWords 12316969972951591662 12316969972951591662), (combineWords 12321755120571230975 0), (combineWords 12321755120571230975 12321755120571230975), (combineWords 12610271374108307200 12610271374108307200), (combineWords 12659337080509235200 12659337080509235200), (combineWords 12659530243715891200 12659530243715891200), (combineWords 12659530246663417775 0)] : List Nat).getD (i - 384) 0
            else
              ([(combineWords 12659530246663417775 12659530246663417775), (combineWords 13527612320720337851 0), (combineWords 13527612320720337851 13527612320720337851), (combineWords 13835269164735971328 13835269164735971328), (combineWords 13889101254044418048 13889101254044418048), (combineWords 13889313181676863488 13889313181676863488), (combineWords 13889313184910721216 0), (combineWords 13902824189954408688 13902824189954408688), (combineWords 14468034567615334600 14468034567615334600), (combineWords 14699749187159851008 14699749187159851008), (combineWords 14699973487531969536 0), (combineWords 14738254668489084040 14738254668489084040), (combineWords 14756269341880667336 14756269341880667336), (combineWords 14757170082422194176 0), (combineWords 14757320200119158920 14757320200119158920), (combineWords 14757390843741259976 14757390843741259976)] : List Nat).getD (i - 400) 0
          else
            if i < 432 then
              ([(combineWords 14757394382794312704 14757394382794312704), (combineWords 14757395207428033728 14757395207428033728), (combineWords 14757395255531667456 0), (combineWords 14757395255531667456 18446744069414584320), (combineWords 14757395257822316680 14757395255531667456), (combineWords 14757395258954271744 14757395258954271744), (combineWords 14757395258966854848 14757395258966854848), (combineWords 14757395258967588864 14757395258967588864), (combineWords 14757395258967641292 9838263505978427528), (combineWords 14757395258967641292 13889313184910721216), (combineWords 14757395258967641292 14699973487531969536), (combineWords 14757395258967641292 14754017507706719424), (combineWords 14757395258967641292 14757170082422194176), (combineWords 14757395259826634751 0), (combineWords 14757395259826634751 14757395258967641292), (combineWords 14757395259826634751 14757395259826634751)] : List Nat).getD (i - 416) 0
            else
              ([(combineWords 14757451553104003071 14757451553104003071), (combineWords 14758239696782871759 14758239696782871759), (combineWords 14771525306237779968 14771525306237779968), (combineWords 14771750701826559231 14771750701826559231), (combineWords 14974415777481871311 14974415777481871311), (combineWords 15987178197214944733 15987178197214944733), (combineWords 16204163393918124224 16204163393918124224), (combineWords 16909585770718358186 16909585770718358186), (combineWords 16924785651392506592 16924785651392506592), (combineWords 16927529800487840426 16927529800487840426), (combineWords 16927600443031988906 16927600443031988906), (combineWords 16927600444109941482 12297829382473034410), (combineWords 16927600444109941482 13889313184910721216), (combineWords 17072020291429597184 17072020291429597184), (combineWords 17072280789786094828 17072280789786094828), (combineWords 17149894301996591616 17149894301996591616)] : List Nat).getD (i - 432) 0
  else
    if i < 672 then
      if i < 560 then
        if i < 496 then
          if i < 464 then
            ([(combineWords 17197558131071778816 17197558131071778816), (combineWords 17197820540979511296 17197820540979511296), (combineWords 17197820544983690922 0), (combineWords 17197820544983690922 14699973487531969536), (combineWords 17197820544983690922 17197820544983690922), (combineWords 17207390839652535500 17207390839652535500), (combineWords 17216886072605147136 17216886072605147136), (combineWords 17216886076613765802 0), (combineWords 17216886076613765802 14757170082422194176), (combineWords 17216886076613765802 17216886076613765802), (combineWords 17216923605465353420 17216923605465353420), (combineWords 17216961134316923562 0), (combineWords 17216961134316923562 14757395255531667456), (combineWords 17216961134316923562 17216961131453612032), (combineWords 17216961134889585868 17216961134889585868), (combineWords 17216961135462248174 12297829382473034410)] : List Nat).getD (i - 448) 0
          else
            if i < 480 then
              ([(combineWords 17216961135462248174 17216961131453612032), (combineWords 17216961135462248174 17216961134889585868), (combineWords 17293822573129236480 17293822573129236480), (combineWords 17294086451893370880 17294086451893370880), (combineWords 17294086455919964160 0), (combineWords 17339123139398922400 17339123139398922400), (combineWords 17348130476094714048 17348130476094714048), (combineWords 17357137812790505696 17357137812790505696), (combineWords 17361376563513262080 17361376563513262080), (combineWords 17361376567555522560 0), (combineWords 17361553176610775200 17361553176610775200), (combineWords 17361623820232876256 17361623820232876256), (combineWords 17361640450346250240 17361640450346250240), (combineWords 17361641274979971264 17361641274979971264), (combineWords 17361641477096079360 0), (combineWords 17361641479790960800 17361641477096079360)] : List Nat).getD (i - 464) 0
            else
              ([(combineWords 17361641479790960800 17361641479790960800), (combineWords 17361641480329937088 17361641480329937088), (combineWords 17361641480868913376 17361641480329937088), (combineWords 17361641480868913376 17361641480868913376), (combineWords 17361641481122672640 17361641481122672640), (combineWords 17361641481138339840 17361641481138339840), (combineWords 17361641481138389184 17361641481138389184), (combineWords 17361641481138401520 11574427654092267680), (combineWords 17361641481138401520 17294086455919964160), (combineWords 17361641481138401520 17361376567555522560), (combineWords 17361641481138401520 18446744073709551615), (combineWords 17361641481391046655 0), (combineWords 17361641481391046655 17361641481391046655), (combineWords 17361644792558187507 17361644792558187507), (combineWords 17361658038237331455 17361658038237331455), (combineWords 17365863670214553855 17365863670214553855)] : List Nat).getD (i - 480) 0
        else
          if i < 528 then
            if i < 512 then
              ([(combineWords 17433981653976478193 17433981653976478193), (combineWords 17577817561837401072 17577817561837401072), (combineWords 17578661999652631539 0), (combineWords 17578661999652631539 17578661999652631539), (combineWords 17723071912712929280 17723071912712929280), (combineWords 17723342345328784885 17723342345328784885), (combineWords 17938111029669066992 17938111029669066992), (combineWords 17940362863843014904 17940362863843014904), (combineWords 18014673391583296000 18014673391583296000), (combineWords 18062524867779689130 0), (combineWords 18062524867779689130 18062524867779689130), (combineWords 18082217421685453040 18082217421685453040), (combineWords 18082228416633958640 18082228416633958640), (combineWords 18084767257870336000 18084767257870336000), (combineWords 18084954904991541930 0), (combineWords 18084954904991541930 18084954904991541930)] : List Nat).getD (i - 496) 0
            else
              ([(combineWords 18085032171453214960 18085032171453214960), (combineWords 18085043205308416000 18085043205308416000), (combineWords 18085043208171727530 0), (combineWords 18085043208171727530 17361641477096079360), (combineWords 18085043208171727530 18085043208171727530), (combineWords 18085043209350738160 18085043209350738160), (combineWords 18085043209519168250 12297829382473034410), (combineWords 18085043209519168250 14468034567615334600), (combineWords 18085043209519168250 18085043205308416000), (combineWords 18158790778715962368 18158790778715962368), (combineWords 18216212550151634124 18216212550151634124), (combineWords 18226067696211984384 18226067696211984384), (combineWords 18226345803934399728 18226345803934399728), (combineWords 18229670572478745804 18229670572478745804), (combineWords 18229710309516177648 18229710309516177648), (combineWords 18229723554386857164 18229723554386857164)] : List Nat).getD (i - 512) 0
          else
            if i < 544 then
              ([(combineWords 18229723555195321596 0), (combineWords 18229723555195321596 14757395258967641292), (combineWords 18229723555195321596 17361641481138401520), (combineWords 18302908165848628736 18302908165848628736), (combineWords 18374123533996261376 18374123533996261376), (combineWords 18374403896593350656 18374403896593350656), (combineWords 18374403900871474942 0), (combineWords 18374403900871474942 14757395258967641292), (combineWords 18374403900871474942 18374403900871474942), (combineWords 18374686483949813760 0), (combineWords 18374910784321932288 18374910784321932288), (combineWords 18374948167717285376 18374948167717285376), (combineWords 18374950366740541440 18374950366740541440), (combineWords 18374961361856821760 18374961361856821760), (combineWords 18374966855136706560 0), (combineWords 18374966855136706560 18446744069414584320)] : List Nat).getD (i - 528) 0
            else
              ([(combineWords 18374966858559310848 18374966858559310848), (combineWords 18374966859129744896 18374966859129744896), (combineWords 18374966859414896640 18374966859414896640), (combineWords 18374966859414940160 18374966859414940160), (combineWords 18374966859414961920 12249977906276641280), (combineWords 18374966859414961920 17294086455919964160), (combineWords 18374966859414961920 18374686483949813760), (combineWords 18374966859414961920 18374873400926579200), (combineWords 18374966859414961920 18446744073709551615), (combineWords 18374966859420532565 18374966859420532565), (combineWords 18374966859431673855 0), (combineWords 18374966859431673855 18374966859431673855), (combineWords 18374967224487182165 18374967224487182165), (combineWords 18374967954631622655 18374967954631622655), (combineWords 18379189048491114255 18379189048491114255), (combineWords 18379752007034601233 18379752007034601233)] : List Nat).getD (i - 544) 0
      else
        if i < 608 then
          if i < 576 then
            ([(combineWords 18389041707765399552 18389041707765399552), (combineWords 18389322297992282112 18389322297992282112), (combineWords 18389322302273879859 0), (combineWords 18389322302273879859 18389322302273879859), (combineWords 18397485201154441040 18397485201154441040), (combineWords 18398892597513158485 18398892597513158485), (combineWords 18410996206198128512 18410996206198128512), (combineWords 18413248040372076424 18413248040372076424), (combineWords 18419722480234004480 18419722480234004480), (combineWords 18420002855699152640 18420002855699152640), (combineWords 18420003538605178880 18420003538605178880), (combineWords 18420003542893920160 0), (combineWords 18420003542893920160 18420003542893920160), (combineWords 18422724872833597440 18422724872833597440), (combineWords 18422724877122972330 0), (combineWords 18422724877122972330 18422724877122972330)] : List Nat).getD (i - 560) 0
          else
            if i < 592 then
              ([(combineWords 18422817601177518080 18422817601177518080), (combineWords 18422817605466914560 0), (combineWords 18422817605466914560 18422817605466914560), (combineWords 18422818334185269930 0), (combineWords 18422818334185269930 18374966855136706560), (combineWords 18422818334185269930 18422818331321958400), (combineWords 18422818335600213760 18422818335600213760), (combineWords 18422818335611355050 12297829382473034410), (combineWords 18422818335611355050 14738254668489084040), (combineWords 18422818335611355050 18422818331321958400), (combineWords 18429010054955990784 18429010054955990784), (combineWords 18429010879577128704 18429010879577128704), (combineWords 18429010879589711808 18374966859414961920), (combineWords 18432107379212156928 18432107379212156928), (combineWords 18432332555757604044 18432332555757604044), (combineWords 18432387754677305088 18432387754677305088)] : List Nat).getD (i - 576) 0
            else
              ([(combineWords 18432388629994982604 18432388629994982604), (combineWords 18432388630837264128 18432388630837264128), (combineWords 18432388630850633676 0), (combineWords 18432388630850633676 14757395258967641292), (combineWords 18432388630850633676 18374966859414961920), (combineWords 18441677528422547456 18441677528422547456), (combineWords 18441958921796059136 18441958921796059136), (combineWords 18441958926089912302 0), (combineWords 18441958926089912302 14757395258967641292), (combineWords 18441958926089912302 18441958926089912302), (combineWords 18442427395352865280 18442427395352865280), (combineWords 18442505391958978800 18442505391958978800), (combineWords 18442520853825519360 18442520853825519360), (combineWords 18442520853841248000 18374966859414961920), (combineWords 18442521883202071200 18442521880339415040), (combineWords 18442521884617670400 18442521884617670400)] : List Nat).getD (i - 592) 0
        else
          if i < 640 then
            if i < 624 then
              ([(combineWords 18442521884633399280 14754017507706719424), (combineWords 18442521884633399280 17361641481138401520), (combineWords 18442521884633399280 18374966859414961920), (combineWords 18442521884633399280 18442521880339415040), (combineWords 18445055228143861760 18445055228143861760), (combineWords 18445336673056194560 18445336673056194560), (combineWords 18445336675919506090 18442521880339415040), (combineWords 18445336677350834170 0), (combineWords 18445336677350834170 18445336677350834170), (combineWords 18445618178097414144 18445618178097414144), (combineWords 18445899631599550464 18445899631599550464), (combineWords 18445899635894321148 0), (combineWords 18445899635894321148 14757395258967641292), (combineWords 18445899635894321148 18445899635894321148), (combineWords 18446462598732840960 0), (combineWords 18446462598732840960 18446744069414584320)] : List Nat).getD (i - 608) 0
            else
              ([(combineWords 18446462599591821312 18446462598732840960), (combineWords 18446462602168762368 18446462602168762368), (combineWords 18446462602741415936 18446462602168762368), (combineWords 18446462602741415936 18446462602741415936), (combineWords 18446462602943528960 18446462598732840960), (combineWords 18446462602943528960 18446462602775101440), (combineWords 18446462602977214464 18446462602977214464), (combineWords 18446462603011031040 18446462603011031040), (combineWords 18446462603022172160 18446462603011031040), (combineWords 18446462603022172160 18446462603022172160), (combineWords 18446462603026759680 18446462603026759680), (combineWords 18446462603027742720 12297641735351828480), (combineWords 18446462603027742720 17361376567555522560), (combineWords 18446462603027742720 18374686483949813760), (combineWords 18446462603027742720 18422537230001766400), (combineWords 18446462603027742720 18442240478376099840)] : List Nat).getD (i - 624) 0
          else
            if i < 656 then
              ([(combineWords 18446462603027742720 18446744073709551615), (combineWords 18446462603027746575 18446462603027746575), (combineWords 18446462603027764565 18446462603027764565), (combineWords 18446462603027764565 18446462603027808255), (combineWords 18446462603027795148 18446462603027795148), (combineWords 18446462603027808000 18446462603027808000), (combineWords 18446462603027808255 0), (combineWords 18446462603027808255 18446462603027808255), (combineWords 18446462667452252175 18446462667452252175), (combineWords 18446462968099962965 18446462968099962965), (combineWords 18446463479201071308 18446463479201071308), (combineWords 18446463698244403455 18446463698244403455), (combineWords 18446465914447528707 18446465914447528707), (combineWords 18446473641093696010 18446473641093696010), (combineWords 18446479160126672655 18446479160126672655), (combineWords 18446481367739863313 18446481367739863313)] : List Nat).getD (i - 640) 0
            else
              ([(combineWords 18446518678120772352 18446518678120772352), (combineWords 18446518892869189632 18446518892869189632), (combineWords 18446518897164104499 0), (combineWords 18446518897164104499 18446518897164104499), (combineWords 18446550907555369040 18446550907555369040), (combineWords 18446556426588345685 18446556426588345685), (combineWords 18446603890271944832 18446603890271944832), (combineWords 18446612136609155072 18446612136609155072), (combineWords 18446612720724672512 18446612720724672512), (combineWords 18446638524888227840 18446638524888227840), (combineWords 18446639212082995360 18446639212082995360), (combineWords 18446649518572874240 18446649515709562880), (combineWords 18446649520004464640 18446649520004464640), (combineWords 18446649520004508160 18446649515709562880), (combineWords 18446650104120060552 18446650104120060552), (combineWords 18446650248717314730 0)] : List Nat).getD (i - 656) 0
    else
      if i < 784 then
        if i < 720 then
          if i < 688 then
            ([(combineWords 18446650248717314730 18446462598732840960), (combineWords 18446650248717314730 18446650245854003200), (combineWords 18446650250148904960 18446650250148904960), (combineWords 18446650250148948650 12297829382473034410), (combineWords 18446650250148948650 14757320200119158920), (combineWords 18446650250148948650 18446650245854003200), (combineWords 18446673709260324864 18446673709260324864), (combineWords 18446674533893996544 18446674533893996544), (combineWords 18446674533894045888 18446462603027742720), (combineWords 18446683364346808520 18446683364346808520), (combineWords 18446686903399861248 18446686903399861248), (combineWords 18446687778714209484 18446687778714209484), (combineWords 18446687779573137408 18446687779573137408), (combineWords 18446687779573189836 0), (combineWords 18446687779573189836 14757395258967641292), (combineWords 18446687779573189836 18446462603027742720)] : List Nat).getD (i - 672) 0
          else
            if i < 704 then
              ([(combineWords 18446725304702468096 18446725304702468096), (combineWords 18446725308997431022 0), (combineWords 18446725308997431022 14757395258967641292), (combineWords 18446725308997431022 18446725308997431022), (combineWords 18446726485818408960 18446726485818408960), (combineWords 18446726485818470400 18446462603027742720), (combineWords 18446727310452191424 18446727310452191424), (combineWords 18446727516610560000 18446727516610560000), (combineWords 18446727516610621680 0), (combineWords 18446727516610621680 17361641481138401520), (combineWords 18446727516610621680 18446462603027742720), (combineWords 18446737480934750720 18446737480934750720), (combineWords 18446738550381608960 18446738550381608960), (combineWords 18446738554676574970 0), (combineWords 18446738554676574970 18446738554676574970), (combineWords 18446740762289765628 18446740762289765628)] : List Nat).getD (i - 688) 0
            else
              ([(combineWords 18446742977061235200 18446742974197923840), (combineWords 18446742978476179200 18446742978476179200), (combineWords 18446742978492825600 18446742978492825600), (combineWords 18446742978492890880 14757394382794312704), (combineWords 18446742978492890880 18374966859414961920), (combineWords 18446742978492890880 18446462603027742720), (combineWords 18446743704342364160 18446743704342364160), (combineWords 18446743707205675690 18446742974197923840), (combineWords 18446743708637331370 0), (combineWords 18446743708637331370 18446743708637331370), (combineWords 18446743850371252224 18446743850371252224), (combineWords 18446743854666219468 0), (combineWords 18446743854666219468 14757395258967641292), (combineWords 18446743854666219468 18446743854666219468), (combineWords 18446744004990074880 18446744004990074880), (combineWords 18446744009285042160 0)] : List Nat).getD (i - 704) 0
        else
          if i < 752 then
            if i < 736 then
              ([(combineWords 18446744009285042160 18446744009285042160), (combineWords 18446744069414584320 12297829379609722880), (combineWords 18446744069414584320 17361641477096079360), (combineWords 18446744069414584320 18422818331321958400), (combineWords 18446744069414584320 18442521880339415040), (combineWords 18446744069414584320 18446650245854003200), (combineWords 18446744069414584320 18446742974197923840), (combineWords 18446744069414584575 18446744069414584575), (combineWords 18446744069414606165 18446744069414606165), (combineWords 18446744069414636748 18446744069414636748), (combineWords 18446744069414649855 18446744069414584320), (combineWords 18446744069415567375 18446744069415567375), (combineWords 18446744069420154965 18446744069420154965), (combineWords 18446744069427953868 18446744069427953868), (combineWords 18446744069431296255 18446744069414584320), (combineWords 18446744069667229455 18446744069667229455)] : List Nat).getD (i - 720) 0
            else
              ([(combineWords 18446744069700915473 18446744069700915473), (combineWords 18446744069987246626 18446744069414584320), (combineWords 18446744070273577779 0), (combineWords 18446744070273630207 18446744069414584320), (combineWords 18446744070286947327 18446744069414584320), (combineWords 18446744070762025040 18446744070762025040), (combineWords 18446744070846240085 18446744070846240085), (combineWords 18446744071570489472 18446744071570489472), (combineWords 18446744071696320512 18446744071696320512), (combineWords 18446744071705198592 18446744071705198592), (combineWords 18446744072277895850 12297829382473034410), (combineWords 18446744072277895850 14757395257822316680), (combineWords 18446744072277895850 18446744071570489472), (combineWords 18446744072277895850 18446744071696320512), (combineWords 18446744072277895850 18446744071705198592), (combineWords 18446744072277917695 18446744069414584320)] : List Nat).getD (i - 736) 0
          else
            if i < 768 then
              ([(combineWords 18446744072283466495 18446744069414584320), (combineWords 18446744072564227003 18446744069414584320), (combineWords 18446744072635858944 18446744072635858944), (combineWords 18446744072648392704 18446744072648392704), (combineWords 18446744072648442048 18446744069414584320), (combineWords 18446744072783186120 18446744072783186120), (combineWords 18446744072837188608 18446744072837188608), (combineWords 18446744072850505728 18446744072850505728), (combineWords 18446744072850558156 0), (combineWords 18446744072850558156 14757395258967641292), (combineWords 18446744072850558156 18446744069414584320), (combineWords 18446744073355848426 18446744072648442048), (combineWords 18446744073423220462 0), (combineWords 18446744073423220462 14757395258967641292), (combineWords 18446744073423220462 18446744069414584320), (combineWords 18446744073423220462 18446744073423220462)] : List Nat).getD (i - 752) 0
            else
              ([(combineWords 18446744073441177600 18446744069414584320), (combineWords 18446744073456844800 18446744069414584320), (combineWords 18446744073456906480 0), (combineWords 18446744073456906480 17361641481138401520), (combineWords 18446744073507435507 18446744069414584320), (combineWords 18446744073620093610 18446744069414584320), (combineWords 18446744073625316010 18446744069414584320), (combineWords 18446744073625336570 0), (combineWords 18446744073625336570 18446744072783186120), (combineWords 18446744073625336570 18446744073456906480), (combineWords 18446744073659022588 18446744073659022588), (combineWords 18446744073692774400 18446744073692774400), (combineWords 18446744073692839680 0), (combineWords 18446744073692839680 18374966859414961920), (combineWords 18446744073692839680 18446744069414584320), (combineWords 18446744073703980970 0)] : List Nat).getD (i - 768) 0
      else
        if i < 832 then
          if i < 800 then
            ([(combineWords 18446744073703980970 18446744069414584320), (combineWords 18446744073703980970 18446744073692839680), (combineWords 18446744073703980970 18446744073703980970), (combineWords 18446744073706209228 18446744073706209228), (combineWords 18446744073708568560 0), (combineWords 18446744073708568560 18446744069414584320), (combineWords 18446744073708568560 18446744073708568560), (combineWords 18446744073709486080 0), (combineWords 18446744073709486080 18446462603027742720), (combineWords 18446744073709486080 18446744069414584320), (combineWords 18446744073709529770 0), (combineWords 18446744073709529770 18446744069414584320), (combineWords 18446744073709529770 18446744073709486080), (combineWords 18446744073709529770 18446744073709529770), (combineWords 18446744073709538508 18446744073709538508), (combineWords 18446744073709547760 18446744073709547760)] : List Nat).getD (i - 784) 0
          else
            if i < 816 then
              ([(combineWords 18446744073709551360 0), (combineWords 18446744073709551360 18446744069414584320), (combineWords 18446744073709551360 18446744073709551360), (combineWords 18446744073709551615 1431655765), (combineWords 18446744073709551615 3435973836), (combineWords 18446744073709551615 4294967295), (combineWords 18446744073709551615 1095216660735), (combineWords 18446744073709551615 93823560602965), (combineWords 18446744073709551615 225176545447116), (combineWords 18446744073709551615 281470681743360), (combineWords 18446744073709551615 281470681808895), (combineWords 18446744073709551615 4222189076152335), (combineWords 18446744073709551615 23925738098196565), (combineWords 18446744073709551615 57421771435671756), (combineWords 18446744073709551615 71777214277877760), (combineWords 18446744073709551615 71777214294589695)] : List Nat).getD (i - 800) 0
            else
              ([(combineWords 18446744073709551615 361700864190383365), (combineWords 18446744073709551615 868082074056920076), (combineWords 18446744073709551615 1085102592318504960), (combineWords 18446744073709551615 1085102592571150095), (combineWords 18446744073709551615 1229782938247303441), (combineWords 18446744073709551615 3689348813882916864), (combineWords 18446744073709551615 3689348814741910323), (combineWords 18446744073709551615 4919131752989213764), (combineWords 18446744073709551615 5787213827046133840), (combineWords 18446744073709551615 6124988953138320640), (combineWords 18446744073709551615 6148820867675914240), (combineWords 18446744073709551615 6148914689804861440), (combineWords 18446744073709551615 9259542123273814144), (combineWords 18446744073709551615 9799982325021313024), (combineWords 18446744073709551615 9838113388281462784), (combineWords 18446744073709551615 9838263503687778304)] : List Nat).getD (i - 816) 0
        else
          if i < 864 then
            if i < 848 then
              ([(combineWords 18446744073709551615 11574427651397386240), (combineWords 18446744073709551615 11574427654092267680), (combineWords 18446744073709551615 12249977903424471040), (combineWords 18446744073709551615 12249977906276641280), (combineWords 18446744073709551615 12297641732488560640), (combineWords 18446744073709551615 12297641735351828480), (combineWords 18446744073709551615 12297829381900372104), (combineWords 18446744073709551615 13835269164735971328), (combineWords 18446744073709551615 13889101254044418048), (combineWords 18446744073709551615 13889313181676863488), (combineWords 18446744073709551615 14468034567615334600), (combineWords 18446744073709551615 14699749187159851008), (combineWords 18446744073709551615 14699973484109365248), (combineWords 18446744073709551615 14738254668489084040), (combineWords 18446744073709551615 14757170078986272768), (combineWords 18446744073709551615 14757320200119158920)] : List Nat).getD (i - 832) 0
            else
              ([(combineWords 18446744073709551615 14757382013288497344), (combineWords 18446744073709551615 14757394382794312704), (combineWords 18446744073709551615 14757395257822316680), (combineWords 18446744073709551615 14757395258765525184), (combineWords 18446744073709551615 14757395258954271744), (combineWords 18446744073709551615 14757395258967588864), (combineWords 18446744073709551615 15987178197214944733), (combineWords 18446744073709551615 17216961134889585868), (combineWords 18446744073709551615 17294086451893370880), (combineWords 18446744073709551615 17294086455919964160), (combineWords 18446744073709551615 17361376563513262080), (combineWords 18446744073709551615 17361376567555522560), (combineWords 18446744073709551615 17361641480329937088), (combineWords 18446744073709551615 18085043205308416000), (combineWords 18446744073709551615 18085043209519168250), (combineWords 18446744073709551615 18229723550950883328)] : List Nat).getD (i - 848) 0
          else
            if i < 880 then
              ([(combineWords 18446744073709551615 18229723554386857164), (combineWords 18446744073709551615 18374686479671623680), (combineWords 18446744073709551615 18374686483949813760), (combineWords 18446744073709551615 18374966858559310848), (combineWords 18446744073709551615 18422818335611355050), (combineWords 18446744073709551615 18432388626559008768), (combineWords 18446744073709551615 18432388629994982604), (combineWords 18446744073709551615 18442521884633399280), (combineWords 18446744073709551615 18446462602168762368), (combineWords 18446744073709551615 18446650250148948650), (combineWords 18446744073709551615 18446687775278235648), (combineWords 18446744073709551615 18446687778714209484), (combineWords 18446744073709551615 18446727512315658240), (combineWords 18446744073709551615 18446727516610621680), (combineWords 18446744073709551615 18446742978492890880), (combineWords 18446744073709551615 18446744070846240085)] : List Nat).getD (i - 864) 0
            else
              ([(combineWords 18446744073709551615 18446744072837188608), (combineWords 18446744073709551615 18446744072850505728)] : List Nat).getD (i - 880) 0

def w4_0 := unpackStates codebook 11 [361415562330379013,72079601500774668,230251002849395083,2107988370017698103,112310212236411397,403920105785899058]

def w5_0 := unpackStates codebook 32 [433485762081787398,3256953574801866865,434038818815018501,5837192899883761703,433792525825672712,135957095383761715,442832733920692305,433757350059420693,234754601654419987,72080809696448823,289133229843416067,289075900652258821,289075901181462021,82196207994339349,3676349430497542925,7296399913678801667,4850664121034883589,1297156177]

def w5_1 := unpackStates codebook 32 [5842580502531279878,289075900618901026,577589955845555720,11823380603217207573,3674960415810584833,288513668504093699,12187875304865080327,216518183501365505,2595202588165874696,507502900688528411,16295156108824675394,311983280599859971,3676910926604346373,505530751245615955,216655686896198707,1239419002058126135,577659250315233044,13272977064061911121,505530957404046337]

def w5_2 := unpackStates codebook 32 [4757226534366872070,4757773446949307749,13925697416318814278,350790423867950849,15279378745814041092,355856968424243713,128425187242099288,5837112966334857735,582163150343717383,17456539642912391249,2108255278859421700,4762082747860668680,4758058457743885556,2257264119841225]

def w5_3 := unpackStates codebook 32 [4758070611404653062,14362267010212405508,16379970424737452293,5837193230644695301,5838332324731748835,5858427776193857005,428212525525435887,9534408463074059345,5837202026748268806,4757639939419604614,4758054729706636675,10611045400632756296,5521671325697]

def w5_4 := unpackStates codebook 22 [4758114591869764102,303486135810787385,1743744099348525832,442832740564469515,3829194396495087652,226307978578887683,72486493884776898,216455936775554051,289075907775498244,2595485171637622021,361473462855336705,433757350104924166,16451939727084431893,505532361030112513]

def w6_0 := unpackStates codebook 32 [361417172926955015,577589955040260359,289075900627191303,216454265707169285,565737505186052,686125404652289,144835398340969217,151159780617158912,152567168385614080,506744052948074752,361417172926464668,577589955040255751,565870649148482,144871682224685825,115130987910004992,12828229777399808002,506096419073950210,3677193506696200736,565926483723267,144880478317708033,196758731156029696,13620861112793759746,506097522914164738,6990998407510753887,216454265726699352,216454265982878980,289076055352891396,565990908252504,84148993]

def w6_1 := unpackStates codebook 32 [289075900627207687,216454265727092485,72059805040575748,566020972872964,144902468567106305,201825280720044288,15062012993552318466,506097522914099714,505532361002320282,216454265831529223,433474766964397572,577589955040253703,8576832828673687573,15350246668238913538,505814944097239554,433756241941103320,361133494665140999,216454265728403206,72059805359343108,72060338639799299,72078776934597635,216454266049856515,72059799504095236,72060132481565699,564603633796099,11274422430466817,72078579349138433,288564636645917699,505543356120892933,433802705031660355,230528100516248387,394500]

def w6_2 := unpackStates codebook 32 [433756242914053639,361417172926523655,361417172933740294,11242961613367030790,1586678854666168065,2812222007104569346,1879695409262166025,85592608029803264,216454351680766979,4829552302975485229,6991280987401684054,361417396885872906,289075900642428678,72059799537649157,72059964977841155,5910705144584340772,116256888358832132,150313152351895567,652748189115547904,14097959633486080,3170815707235812097,433765047496738051,5910231593356166211,174130693]

def w6_3 := unpackStates codebook 32 [505814944097242887,433803804509812803,361444879861365827,289075900642690822,216454269707421189,564612223599876,27066707940213505,72059887634612993,5910433565212279825,116538371371828765,11459133291655921673,505814944097241345,433757350059311858,361417172926526471,289076106786047750,3748406676642866437,216518252187353405,1960196148765275141,361223659752588291,361432849641120835,5909927028618298179,375859272037303597,2145]

def w6_4 := unpackStates codebook 32 [365920772553836807,311316891895668050,133807289672491301,134651699487916897,7007426233826926945,380644349967422030,5910192010916107090,303503715112977721,110395387018756869,361417397137376259,2667542765235176997,6197964276040071,213084275493503274,17728143972955652098,505814944097239554,361417172926464759,289075900627220487,289075900633319173,5]

def w6_5 := unpackStates codebook 32 [5549563943657299975,289075900627220743,216454265730434821,216454269925524740,566240016205060,985192567407361,149470935068705537,72098293198422051,5909860719654077197,6991945095667909904,234751230459666709,216454265882215684,361417172927710468,531717642841564769,216454263600518753,9440115497195930884,9661915565358383107,9950145941510094851,10094261129585950723,10166319827447250947,10238377421468401667,10310435011211362307,10454549099775590403,5514788405251]

def w6_6 := unpackStates codebook 32 [577589955041821191,295042976054051636,361417174019278341,433757350042769174,505532361002295318,1587523279596309014,4270263490977136944,307094715776566788,6992508032301204997,11247183738019656711,11607471708205940995,3609079865195692033,216511457549032192,11679529302583609348,11463360918176596225,11607471708205940995,2528214859427021059,577676842497147136,11751604883661340769,11823644486007848963,11751589090993176579,6995786784978305025,30132076800]

def w6_7 := unpackStates codebook 32 [721987726217380359,216456061346260562,216458268959442180,216454678366782724,289075916348721156,216458298656163333,289075916400035076,433756242002978053,2667825344052180517,232555531221613875,3748688151807526405,361417392053814096,118823153794965766,73108886152020737,216458367995282435,361414985699886597,433757341480330502,4482214147705683237,361415314078303233,6992508049927962932,433756242003895559,2667824240212033829,14061650926322648002,21542142211]

def w6_8 := unpackStates codebook 32 [361133501761716743,3748687043706365190,361133718053781840,271945541125562630,73120980796703489,216458415239922691,289076245233468676,6992508049911120180,73125378866086379,216458432419791875,289075907793323268,2667542765240329479,2668489453387055425,15070457242853639120,86734996299251971,289076287761810435,433757350106965256,235038224702057253,442850332751562507,230816099500563237,1694365722739979]

def w6_9 := unpackStates codebook 32 [721987726647230983,4126148302922254177,14137931749778458117,217258159105180673,289079049425650948,577589956401497605,2668387190165462821,16583667821473629155,95179249912382211,289076652834030595,216647930224903685,244079531315823876,6991663643721336068,361417185458988310,17596695158831968820,217291208878523139,361417175916086532,9382129438508187188,217442941466313476,6990998409409987844,1411785890935902]

def w6_10 := unpackStates codebook 32 [289076489020768775,3748406675863254024,10030746040900256578,216651293111157508,6991280983378232837,289076674560483594,3748969625769292807,289518127740617563,433756257312310789,10823282418778412340,217464931698868996,505532364059051268,367117071336811572,3748689254596359174,5910242588470084644,4054092202930931205,2396766046028760581,433757356941379077,951392039894031668,397315]

def w6_11 := unpackStates codebook 32 [508910112279101959,7022626123087873106,333042168170504558,289076687445296131,1460018418010895368,459750913096222213,5910716478002367073,3749054305421887014,124187665187996833,361415769344902147,3748689254648329222,6991843171811459909,6991280986306393166,3748689254648591370,125313560984355212,31692555524]

def w6_12 := unpackStates codebook 32 [433757697951662599,230834086894176865,361607671989929130,12845117176519148294,433758128556016644,340939889912887875,4829553155446605060,383374846710925126,341502845721927942,4829270593843168772,289568769666450624,433561642950148869,4829935786300344929,289572068184556739,7224625941022982917,4829270594010940676,134480269]

def w6_13 := unpackStates codebook 32 [289577290797416967,126174491277214469,15367135168221611780,433476782428390660,349102659942537027,4829553155496936708,383374786581379885,112100739702743302,4829270581042152964,747885628745864763,127581863421276257,16159765404120712964,361419244224971780,361664846644911171,16664169660532736774,433758339009414148,354450688795011651,1284]

def w6_14 := unpackStates codebook 32 [289615773704389127,508996949186921221,7022907598064583762,6652387499401699591,289619347220025861,14358326655561646854,433754898740675841,6991844271372646211,293933570362724614,747886028362437127,443131803718518625,356702494195648082,5910417065243772421,1614]

def w6_15 := unpackStates codebook 32 [505560956911223303,5910799733152417106,506182198719809062,4829553155631155025,361687936355599606,5495242588950250246,6991280976802547716,747885631694979850,360080188346007107,747885631937644037,1536315028878224993,360795132932542983,6991281404013666566,96117154058]

def w6_16 := unpackStates codebook 32 [360795957463351815,433754928805536006,5910136159148902241,5910136211993134481,2689217431801562744,139999760630571366,11552301515864672097,7372963243323688197,114087547090784773,589498782755148296,5911026540275159378,5910136345137120688,5910695038777886130,13569917682387976659,5522209244677]

def w6_17 := unpackStates codebook 32 [6649850735737438727,6990135694767228513,361910102117863943,5911011147078816850,5910136443921368518,5910136456806270410,5910417944667817420,8309713502302701007,6991277487256133895,419769380324659722,132664899851801094,420613801026867719,7014463097524277766,9212804161885]

def w6_18 := unpackStates codebook 32 [5549846526752195079,18329938544187276385,6991424322247549189,6991434217935561054,475799391544870548,11628582998739688289,11844755793738359046,6991459506704507142,480584466484496040,12565331777067330657,6991470501821440262,483399216436151986,440161]

def w6_19 := unpackStates codebook 32 [13260009088810484231,6991480397426680070,6991482598289639099,486213966371030717,487058391334742625,488184538749912161,14510886932055508833,14655002128726712582,14799243308149006598,6991502387578560774,6991504586683933050,1920165983880913]

def w6_20 := unpackStates codebook 32 [15205564127834538503,6991510084242399494,6990126898614788362,493813791178426071,494658216175695201,16240269292045000545,17177018027430273286,6991528775941185793,6991530976700596720,498598866084495857,531708375822953569,17753473355182698337,1]

def w6_21 := unpackStates codebook 32 [17295234354934448647,10831744659763585286,15587527882439788289,15731643070549198341,15803701746902107653,15947815852713313797,15659585476595156485,6363874370759296769,16524277687314941537,16740449387315070469,15803700664855561733,7019529648737486337,15875753785545941258,16019874529099777537,7704623056385]

def w6_22 := unpackStates codebook 32 [135393874746016263,602728115187372550,10908041970880415825,7521300039795368193,476362765821710689,7809534642366776929,5571242329095892321,7007624462294124129,5910418099287777543,5910418107876640243,11413227636287]

def w6_23 := unpackStates codebook 32 [522140492746457607,5910418112171341409,5910695120382330496,5910695124677297793,16668393284218979918,7007638755945285121,5910518618685595911,433754933100478953,4829553171603064673,361840768471860610,9818698231235035910,433759026204247301,399768160062245443,4829553171804390917,361853962611393935,6618638205702]

def w6_24 := unpackStates codebook 32 [361860284719038983,10971619735843062534,433754662517474565,747995978065594435,403427335804684129,11259850332961965573,376052296586757381,376124262018290499,404834715481825542,2400988350900274693,12052483646412964614,433759159348233477,747977286367918403,407930935364945761,4829553172458702341,433848884486538677]

def w6_25 := unpackStates codebook 32 [722078985676128775,4829553172492257121,289542316962940347,433757357226591749,12985010244228001588,289556610614100996,433757357444695557,14642334907100351028,289580799869912068,6991280987186660869,450168679406657881,367093071093250371,3748688240984339462,127002414955103452,361419218203509784,307095818322064390,3333516262551651845,14137931749778458117,376081578650305537,6]

def w6_26 := unpackStates codebook 32 [361417185492468231,433757350108603654,2667825344052195621,18096877296270115830,287145184029049603,3819529831071417347,289076485330109443,433757350934152709,433814799648885345,1586961433462178597,1588087333389926789,1586961433483084721,1586961433483084741,1586961433483084166,1588087333389926824,1586961433483084746,1586961433483084167,1588087333389926827,307094715755594049,216454272207226159,72061476806198532,995088188900355,3674945018369671937,267706917961597738,268269867915019009,268551342891729665,118806655281660673,268832813556629802,25853952769]

def w6_27 := unpackStates codebook 10 [433757350062063623,4562717485847107937,303487225356174086,433757457469474309,433757350059420182,1694364652090390]

def w7_0 := unpackStates codebook 32 [361417172926495751,144671575444096625,18088714521945506048,433757350059311617,289075900627155976,216454267778041349,18232834571965105412,433757350059311617,361417172926496263,72059801618089585,144677072978379779,9225630455280369920,433757350059311618,289075900627190024,72059803832681989,151205968729146371,596029858840832,72059926574596865,289074810210092292,361417172961072645,1658736448704091926,1586678854666158601,464157751384276994,144822208537102961,9513860831432081664,433757350059311618,289075900627191048,72059803916568069,100992003]

def w7_1 := unpackStates codebook 32 [289075900627191816,72059803966899717,144831004606268419,10090321583735505152,433757350059311618,289075900627193096,72059804034008581,151275237961696259,150313620520239360,506216274481840384,1586959221524667929,2312042072967741983,149205952749568002,72082977395573505,72059832085382147,72059891936723971,536221311182373891,10378553454642660961,433757350059311618,289075900627194120,72059804101117445,144839800699290627,10666782336038928640,433757350059311618,289075900627195144,72059804168226309,144844198745801731,10955012712190640384,433757350059311618]

def w7_2 := unpackStates codebook 32 [289075900627196168,72059804235335173,152873927868482563,598228915781888,216456533792654595,361133495018718725,289075900627621638,216454266066657541,5910817325606896900,11171186989059868165,433757350059311618,289075900627197192,72059804302444037,144852994838823939,11531473464494063872,433757350059311618,289075900627198216,72059804369552901,144857392885335043,11819703840645775616,433757350059311618,289075900627199240,72059804436661765,153156502356820995,72640429790921728,288511950282163460,216454265832932869,588260268180740,2939020434998017]

def w7_3 := unpackStates codebook 32 [361417172926471944,6992508049927979783,216454265724930055,565874960762116,191974756063642369,578155116952092674,361417172926464683,216454265725257734,565892140631300,193100655970484993,578155116952092674,361417172926464687,216454265725585414,564706729657604,194508030854038273,506097522914164738,1586961433483153952,654998889417605143,235037120341803010,289075900628534532,230817662990616069,578537774345749764,361417172926464692,216454265725913094,565935090304260,196196880714302209,578155116952092674,361417172926464698,216454265726306310,565965155075332,25853952769]

def w7_4 := unpackStates codebook 32 [289075900627205896,72059804872869381,144890378234168323,6847729852028748032,3748406675803996690,72059887634612993,1662398936700486659,146673777487643393,216511453237281024,289075900628534532,82480350264100357,531717642835526659,289075900627206920,72059804956755461,144896975303934979,14485834820049109248,433757350059311618,289075900627209736,72059805124527621,144906870908584963,15134353166390460672,433757350059311618,289075900627211016,72059799940367877,144911268955096067,1659583081297936640,2667542765235077641,588260263002368,8175283494252184321,10]

def w7_5 := unpackStates codebook 32 [361417172926469896,433757350059316743,8577113603694490721,1586678854666158601,464157751384276994,289075900627211784,72059805258745349,144916766513234947,15710813918693884160,433757350059311618,289075900627213832,72059805392963077,144924463094629379,16215217076959379712,433757350059311618,289075900627214856,72059833847121413,216454266066633731,573137750459652,72059891929580289,752499646412424195,380645454878214001,216454265728862214,566128363832580,208581779689571073,578155116952092674,289075900627616128,361417172926469893,289075900833531910,1541]

def w7_6 := unpackStates codebook 32 [289075900627635976,361417169067710213,433757350059320838,144931060188252785,16647562641186947328,433757350059311618,289075900627216392,572852017825285,72059891929580289,11274426691945475,146673777487643393,5332850219069669632,72099401333735680,361428455906411564,752389231359509510,2036759550967875441,361417397154219268,361417173798754054,216454265729320966,72059960699520260,216454355975734275,433757625021432860,289075900627217416,572852034602501,72059891929580289,146692477792093187,3603467962159399168,72099401333670144,100991788]

def w7_7 := unpackStates codebook 32 [363387497763448840,8145447146720875270,377267754114110215,216454265729517574,566171313505540,148346134673490689,6480543076253952,383375537378427649,72059831741253638,216454266066633731,573021786342660,9853922076525313,937030360779457281,433483572788462595,752453466924057683,442023491703801713,289075900627131912,72059805694952965,144571519862113283,17512253769642082560,433757350059311618,289075901029812488,361417172931192325,2739600359273017894,7072345779620347939,21542142208]

def w7_8 := unpackStates codebook 32 [289076179766479112,3820464269845345541,84219313694900570,289076249375343619,3820464269847311621,4774947019708008705,361417560614568963,219906745143864388,4901328181556151556,309432280412163331,296202956512252677,309713755389514501,3342239377815524101,7063117982291943941,8144022177006617889,8152202685413945608,27672539496]

def w7_9 := unpackStates codebook 32 [361417172926466312,8173313609314234731,506216288927314287,8143919912117600864,566222853402886,215055704153916161,578155116952092674,361417172926464767,289075900628272902,9368059002938093829,1659019027521011715,433757350059312004,361417172926564119,289075900652918534,216454272392824325,72061520024306948,1006152024654851,257856393288352513,10743062054727516416,1659019027521011715,433757350059312022,433757350064167447,3820746848661602342,8167683669880996609,10]

def w7_10 := unpackStates codebook 32 [361417172928037384,433815967861006855,2018515357962352196,72061545794110724,1012749094421507,117118904933024513,11103350024917156096,1659019027521011715,8144202490934526026,259826724232655225,3465245056896794880,82760261764841728,361487563229502467,289075900620805894,216454272610928133,84161233171121412,361417173815919875,5982874919652454662,1659019153417569583,433757350059312030,361417172926439959,289075900654294790,216454272694814213,216454407800620292,530177197316]

def w7_11 := unpackStates codebook 32 [361417172928627208,459936873868390666,72059394015584519,72164345551062019,1025943233954819,263204417845854977,7068124758793191680,752389231359492352,216454272795477873,72061618808554756,1031440792093699,264611792729408257,11895983559334363392,8144202490934525953,289075907119814151,216458307882610949,216458312177550596,216458325062452484,216458329357419780,216458333652387076,289132195367748868,433757350062786053,83921350355583796,73111089487086595,86761526345925635,361417173815919876,6]

def w7_12 := unpackStates codebook 32 [433757342476009991,433757350059557926,433757350059419686,3820746844333685286,433843124918551297,433757350059559206,433757350059420454,3820745744822058534,2739984101783372545,2739882938089931181,2739882938089931726,86699807615300688,274479911400702979,90394175308301057,86736101934695427,536221311182373891,433757350059561510,433757350059561766,433757350059562022,8144202490934549030,2739883295914815754,2739882938089931733,2739882938089931734,1694364648670168]

def w7_13 := unpackStates codebook 32 [289075917119029768,361180778650273285,311599417948062726,3338019930899547653,1748529174883272197,216458492566177028,289076017195517188,433804633391302149,216458501156111698,216458509746046212,219833404852929796,8144202490938918404,279264990307119370,279546459169489665,280390884099621633,280672359076332289,95180349424009985,361417460773290821,454408396511801606,433757350059566886,433757350059421222,2673]

def w7_14 := unpackStates codebook 32 [289075917370688008,289075917389956613,289075907860497925,282039189509309957,217276919522329603,289079122708530436,361417185529497093,433757350108804358,3820746848659043637,17885208113783702519,286599826261672707,289133302932374531,361417185764378117,433757350109590790,3820746848659079221,9526527205384062081,325724848024453892,234875702636512259,464157751388603652,3820746848659080757,4770725998880817545,536221311182373891,3820746848659081525,10102987957687485578,6580661780488651524,394499]

def w7_15 := unpackStates codebook 32 [361417525130428936,217453940894421510,289079809903297796,361417175949706757,433757350119027974,3820746848658896181,10463275927877125264,329384022721692420,289175084374230019,10967680649618589189,123344339769492228,217467135033934851,361417358499513604,373608585521426694,226364181247513350,433803534967112964,289079861442905426,361417188431955461,433757350120011014,311599413653081397,536340058512360965]

def w7_16 := unpackStates codebook 32 [2739317827734340104,1239905385721520646,1514621539885319171,289079887212732678,361417176033592837,433757350120273158,311598315231986997,11832371778073724421,124751714653045508,11904432670572348419,335013522255905540,216608416452641795,12106578529379288324,289544584705672196,433757357244417541,12917456249817443908,289555579821949956,433757357412189701,5063178499683302468,5910417077101266251,433757357546407429]

def w7_17 := unpackStates codebook 32 [289569594216022536,5982473876372981253,125894108777940228,361419119687763204,311316840244855814,361419123982758149,4901610759203406854,536221311182373963,346007539022050884,361419154047501572,4901610759258063878,346851963952169408,361419166932403460,4901610759258260486,347977863859012819,433757703371097348,289595162264406641,5982474773584938501,15799760012643271940,100992004]

def w7_18 := unpackStates codebook 32 [361440271277228552,311599413941978118,288728747083892229,433757358083278341,361504051593762372,433757358116832881,2036759550090338884,4902011009075905796,355014738276779240,361419291486455044,311599419039106054,536331262419338757,531713955002197602,433789579578126163,1514708134999102532,361419304371380486,6618613629958]

def w7_19 := unpackStates codebook 32 [2451397470911988232,361419330141184262,752389231364293638,433757358553040753,752389231359412804,18249718208624131140,361431754441294852,536216450554622214,433758986496640865,399504277271578451,5982474676429063685,361859528889009555,403726401926615814,2689500021959886341,5982575833496290862,361873822540169620,1514049764741894]

def w7_20 := unpackStates codebook 32 [389002828762317320,10759950553357439750,8144202672665658625,5982474898772553994,360799599679833514,12417275216230306566,433759181091505413,409637376433172051,752389232086156805,5982474677049821041,433754941958784343,411889176246604627,5982474677133706757,361900210819237305,8145447146724545286,13786369502952182535,7063369664386434309,1541]

def w7_21 := unpackStates codebook 32 [452897648475636231,414985400990679379,387596683771577861,5982474677335033457,433789579578115525,361916703517510257,15011348601597940486,8144202917478794501,433759335710421258,15155468651580453715,433754959138653445,10810136666380031827,7063335094446354689,7063339522557608409,7063339552622379482,6605078922819]

def w7_22 := unpackStates codebook 32 [16070255256289673736,6728665923431040513,434010645846889841,8144220486905170017,17753759550345277706,17897874491818771973,18041989679928182277,8145447147280664069,7063339659997638919,7063335154575868389,7063340226932246146,8145447147213555278,471296888955036167,6]

def w7_23 := unpackStates codebook 32 [10017417357103727112,10187711932260288006,7521580952890508806,473548694928126214,474674588753814022,475237538707497478,462008214802227718,434207458445036145,434209657444540002,11921316702409106018,8144389876124119302,8175283497228895923,8144411866358182250,1081149125]

def w7_24 := unpackStates codebook 32 [433757350059311624,8176972839851225451,15668306693619085691,7814155956771320070,16316825044255170161,496646573786558726,7958149607643541361,140298812902174577,536217451802062193,141706254484632945,8385986151995013233]

def w7_25 := unpackStates codebook 32 [7639516753852105223,6991681236081197153,7024315222063669593,17109575691976601866,8030201738490114305,6995903347941306993,7881992456960238197,531714405980594439,141706254484632945,1612572312429787249,410450]

def w7_26 := unpackStates codebook 27 [6991842832440885766,506199786674017030,2460745532701804385,506129748109185542,4054090709320533857,5982474855206094341,4901610987935106337,433848884486552623,303487225354599492,433757458846254597,296169975469840436,361417396885783841,433757457471383046,361417173630982664,361417173630977798,361417452119398150,6]

def w8_0 := unpackStates codebook 32 [361417172926476551,216454266100385393,152568260867785988,383375536891822336,289075900629059590,2308101427643483653,3748689254620921858,582775623451651,216494964874674945,72059891980043524,216454351680766979,72060085253571844,649845832745987,148064659696780033,2884562179942711552,578155116952092674,433757350059311657,361417172926466311,216454368793724529,216454575304344836,216454472225129732,216454407800620292,216454678383559940,216511432081409284,289076287778456836,361417173650245125,433757350064629254,2739882938089951782,6618611925505]

def w8_1 := unpackStates codebook 28 [361417559490167304,3820746848661681414,235652855477043981,361496347243054340,2036759550095606790,433757385543517444,3315850018296187972,4346824684681233925,7445301228077254149,2765779808512312837,7063447835796201990,752500745930081897,536332363591937137,123800161]

def w9_0 := unpackStates codebook 1 [433757350059311623]

def stateIndex : Nat → StateIndex
  | 4 => .block w4_0
  | 5 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966858559310848)] (.branch [(combineWords 12297829382473034410 12297829381900372104), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277895850 18446744072277895850)] (.block w5_0) (.block w5_1)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462598732840960)] (.block w5_2) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446649520004508160 18446649520004508160)] (.block w5_3) (.block w5_4)))
  | 6 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18445899635894321148 14757395258967641292)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258765525184 14757395258765525184), (combineWords 17361641481138401520 17361641481138401520)] (.branch [(combineWords 12297828652328593920 12297828652328593920), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.branch [(combineWords 3689573991287357439 0)] (.block w6_0) (.branch [(combineWords 12249977906276641280 12249977906276641280), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17216698429492559872 17216698429492559872)] (.block w6_1) (.block w6_2))) (.branch [(combineWords 12297829382473034410 9838263505978427528), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277895850 18446744071705233544)] (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462601596108800 18446462601596108800)] (.block w6_3) (.block w6_4)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216)] (.block w6_5) (.block w6_6)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18085043209519168250 17361641481138401520)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17216698428347252736 17216698428347252736)] (.block w6_7) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361588498421825728 17361588498421825728), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14757395258967641292)] (.block w6_8) (.block w6_9))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966858559310848)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966855136706560 18374966855136706560), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462598732840960), (combineWords 18446744073709551615 18446744069414584320)] (.block w6_10) (.block w6_11)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18422818335611355050 18422818331321958400)] (.block w6_12) (.block w6_13))))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744072837188608)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446742974197923840 18446742974197923840)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462602775101440 18446462602775101440)] (.block w6_14) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462602775101440)] (.block w6_15) (.block w6_16))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 5787213827046133840)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744072277895850 18446744071705233544)] (.block w6_17) (.block w6_18)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14757395258765525184)] (.block w6_19) (.block w6_20)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446603890271944832 18446603890271944832)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277852160 18446744069414584320)] (.block w6_21) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072648442048 18446744072648442048), (combineWords 18446744073709551615 18446744069414584320)] (.block w6_22) (.block w6_23))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361644792558187507 17361644792558187507)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446726485818470400 18446726485818470400), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14757395258967641292)] (.block w6_24) (.block w6_25)) (.branch [(combineWords 14757395258967641292 14757395258967641292), (combineWords 16927600444109941482 16927600444109941482)] (.block w6_26) (.block w6_27)))))
  | 7 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361376567555522560 0)] (.branch [(combineWords 11574427654092267680 11574427654092267680), (combineWords 12297829382473034410 0)] (.branch [(combineWords 71777214294589695 71777214294589695), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.branch [(combineWords 1431655765 1431655765)] (.block w7_0) (.branch [(combineWords 281470681743360 281470681743360)] (.block w7_1) (.block w7_2))) (.branch [(combineWords 3674993371882992384 3674993371882992384)] (.block w7_3) (.branch [(combineWords 6148914691236517205 6148914691236517205), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.block w7_4) (.block w7_5)))) (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 12297829382473034410)] (.branch [(combineWords 12297641735351828480 12297641735351828480), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920)] (.block w7_6) (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292)] (.block w7_7) (.block w7_8))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395255531667456 14757395255531667456), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14757395258967641292)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.block w7_9) (.block w7_10)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17149969068787297792 17149969068787297792), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18446462603027742720 18446462603027742720)] (.block w7_11) (.block w7_12))))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446650250148948650 0), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 0)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966855136706560 18374966855136706560), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072850558156 18446744072850558156)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17294086455919964160)] (.block w7_13) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18229445395933298688 18229445395933298688), (combineWords 18374966859414961920 18374966859414961920)] (.block w7_14) (.block w7_15))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18442520853841248000 18442520853841248000)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18422817605466914560 18422817605466914560)] (.block w7_16) (.block w7_17)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462602775101440 18446462602775101440), (combineWords 18446744069414584320 18446744069414584320)] (.block w7_18) (.block w7_19)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073692774400 18446744073692774400)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446742974197923840 18446742974197923840), (combineWords 18446744073709551615 0)] (.block w7_20) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744072266754560 18446744072266754560)] (.block w7_21) (.block w7_22))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 9838263505978427528)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 0), (combineWords 18446744073709551615 12297829382473034410)] (.block w7_23) (.block w7_24)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277895850 18446744069414584320)] (.block w7_25) (.block w7_26)))))
  | 8 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18229723555195321596 18229723555195321596)] (.block w8_0) (.block w8_1)
  | 9 => .block w9_0
  | _ => .block []

def states (s : Nat) : List (List Nat) := (stateIndex s).entries

def insertOrdered (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertOrdered a bs

def sortState : List Nat → List Nat
  | [] => []
  | a :: bs => insertOrdered a (sortState bs)

lemma insertOrdered_perm (a : Nat) (ws : List Nat) : (a :: ws).Perm (insertOrdered a ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    simp only [insertOrdered]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap b a bs).trans (List.Perm.cons b ih)

lemma sortState_perm (ws : List Nat) : ws.Perm (sortState ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons a bs ih => exact (List.Perm.cons a ih).trans (insertOrdered_perm a _)



def listed (s : Nat) (ws : List Nat) : Bool := (stateIndex s).lookup (sortState ws)

lemma listed_mem {s : Nat} {ws : List Nat} (h : listed s ws = true) :
    (sortState ws) ∈ states s := StateIndex.lookup_mem _ _ h

def blocked (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => ws != [goal]
  | s + 1 => !(nextD truthMask (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(listed s ys)))

private lemma validPairs :
    pairs.all (fun p => truthMask.testBit p.1 && truthMask.testBit p.2 &&
                      !goal.testBit p.1 && goal.testBit p.2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_0 : w4_0.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_0 : w5_0.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_1 : w5_1.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_2 : w5_2.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_3 : w5_3.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_4 : w5_4.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_0 : w6_0.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_1 : w6_1.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_2 : w6_2.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_3 : w6_3.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_4 : w6_4.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_5 : w6_5.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_6 : w6_6.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_7 : w6_7.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_8 : w6_8.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_9 : w6_9.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_10 : w6_10.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_11 : w6_11.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_12 : w6_12.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_13 : w6_13.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_14 : w6_14.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_15 : w6_15.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_16 : w6_16.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_17 : w6_17.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_18 : w6_18.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_19 : w6_19.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_20 : w6_20.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_21 : w6_21.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_22 : w6_22.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_23 : w6_23.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_24 : w6_24.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_25 : w6_25.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_26 : w6_26.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_27 : w6_27.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_0 : w7_0.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_1 : w7_1.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_2 : w7_2.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_3 : w7_3.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_4 : w7_4.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_5 : w7_5.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_6 : w7_6.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_7 : w7_7.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_8 : w7_8.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_9 : w7_9.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_10 : w7_10.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_11 : w7_11.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_12 : w7_12.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_13 : w7_13.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_14 : w7_14.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_15 : w7_15.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_16 : w7_16.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_17 : w7_17.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_18 : w7_18.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_19 : w7_19.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_20 : w7_20.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_21 : w7_21.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_22 : w7_22.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_23 : w7_23.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_24 : w7_24.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_25 : w7_25.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c7_26 : w7_26.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c8_0 : w8_0.all (blocked 8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c8_1 : w8_1.all (blocked 8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c9_0 : w9_0.all (blocked 9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedStates (s : Nat) (hs : s ≤ 9) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · simp only [states, stateIndex, StateIndex.entries, List.all_nil]
  · simp only [states, stateIndex, StateIndex.entries, List.all_nil]
  · simp only [states, stateIndex, StateIndex.entries, List.all_nil]
  · simp only [states, stateIndex, StateIndex.entries, List.all_nil]
  · simp only [states, stateIndex, StateIndex.entries, c4_0]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11, c6_12, c6_13, c6_14, c6_15, c6_16, c6_17, c6_18, c6_19, c6_20, c6_21, c6_22, c6_23, c6_24, c6_25, c6_26, c6_27]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, c7_8, c7_9, c7_10, c7_11, c7_12, c7_13, c7_14, c7_15, c7_16, c7_17, c7_18, c7_19, c7_20, c7_21, c7_22, c7_23, c7_24, c7_25, c7_26]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c8_0, c8_1]
  · simp only [states, stateIndex, StateIndex.entries, c9_0]

private lemma impossibleState : ∀ s ≤ 9, ∀ ws ∈ states s, ¬ RunD truthMask goal s ws := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs ws hw hrun
    have hc := List.all_eq_true.1 (checkedStates s hs) ws hw
    cases s with
    | zero => simp [blocked, zero_done hrun rfl] at hc
    | succ s =>
      have good (ys : List Nat) (h : RunD truthMask goal s ys) :
          (coversP pairs s ys && !(listed s ys)) = true := by
        have hcov := coversP_ok (by decide +kernel : truthMask &&& truthMask = truthMask) pairs validPairs h
        by_cases hls : listed s ys = true
        · exact False.elim (ih s (by omega) (by omega) _ (listed_mem hls)
            (Run.perm (sortState_perm ys) h))
        · simp [hcov, hls]
      have hn := nextD_complete hrun s rfl ws (List.Perm.refl _) _ good
      simp [blocked, hn] at hc

def rootCheck (s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || listed s ws

def inputSubsets : List (List Nat) := roots.sublists

def rootCheckAt (i : Nat) : Bool :=
  (List.range 10).all (fun s => rootCheck s (inputSubsets.getD i []))

private lemma subsetCount : inputSubsets.length = 128 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_0 : ∀ i, 0 ≤ i → i < 16 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 0 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_16 : ∀ i, 16 ≤ i → i < 32 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 16 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_32 : ∀ i, 32 ≤ i → i < 48 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 32 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_48 : ∀ i, 48 ≤ i → i < 64 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 48 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_64 : ∀ i, 64 ≤ i → i < 80 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 64 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_80 : ∀ i, 80 ≤ i → i < 96 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 80 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_96 : ∀ i, 96 ≤ i → i < 112 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 96 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_112 : ∀ i, 112 ≤ i → i < 128 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 112 = true)

private lemma checkedRoots : ∀ i, 0 ≤ i → i < 128 → rootCheckAt i = true :=
  range_split rootBlock_0 (range_split rootBlock_16 (range_split rootBlock_32 (range_split rootBlock_48 (range_split rootBlock_64 (range_split rootBlock_80 (range_split rootBlock_96 (rootBlock_112)))))))

private lemma impossibleRoot {s : Nat} {ws : List Nat} (hs : s ≤ 9)
    (hsub : ws.Sublist roots) (hrun : RunD truthMask goal s ws) : False := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (show ws ∈ inputSubsets from List.mem_sublists.2 hsub)
  have hc : rootCheck s ws = true := by
    have hv := checkedRoots i (Nat.zero_le i) (subsetCount ▸ hi)
    have hv' := List.all_eq_true.1 hv s (List.mem_range.2 (by omega))
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h] using hv'
  have hcov := coversP_ok (by decide +kernel : truthMask &&& truthMask = truthMask) pairs validPairs hrun
  have hlen := run_len hrun
  have hblocked : listed s ws = true := by
    simpa [rootCheck, hcov, Nat.not_lt.mpr hlen] using hc
  exact impossibleState s hs _ (listed_mem hblocked) (Run.perm (sortState_perm ws) hrun)

private def rowInput (r : Fin 128) : Fin 7 → Bool :=
  fun i => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 128,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 128, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 128,
    ((combineWords 17213015890105264832 17213015889532733632) : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      ((combineWords 17213015890105264832 17213015889532733632) : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 128
  · rw [domainRows ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
    have h1 := execN_bit C.gates roots r hlt (fun g hg => (hfan g hg).1)
    have h2 := congrArg (fun l => l.getD C.output false) h1
    rw [rootsAgree ⟨r, hlt⟩] at h2
    have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
        ((execN C.gates roots).getD C.output 0).testBit r := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (execN C.gates roots)[C.output]? with
      | none => simp
      | some v => rfl
    rw [hgd] at h2
    change ((execN C.gates roots).getD C.output 0).testBit r =
      C.eval (List.ofFn (rowInput ⟨r, hlt⟩)) at h2
    exact h2.trans ((hrep _).trans (targetIndex ⟨r, hlt⟩))
  · have hd : truthMask.testBit r = false := by
      apply Nat.testBit_lt_two_pow
      have h21 : truthMask < 2 ^ 128 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      ((combineWords 17213015890105264832 17213015889532733632) : Nat).testBit (tableIndex x)) : False := by
  have hsup0 : ∀ v ∈ roots, Avail truthMask roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& truthMask = target &&& truthMask := rowOutAgree C hfan hrep
  have hav_out : Avail truthMask bank out := by
    by_cases hi : C.output < (execN C.gates roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  have hn : ¬ IsConst truthMask target := by unfold IsConst target truthMask; decide
  obtain ⟨s, ws, hsp, hnd, hrin, hrun⟩ :=
    reach_to_run (by decide +kernel : truthMask &&& truthMask = truthMask) hn hr (avail_of_eq hout hav_out)
  have hmask : roots.map (· &&& truthMask) = roots := by decide
  rw [hmask] at hrin
  have hrnd : roots.Nodup := by decide
  let sub := roots.filter (fun x => decide (x ∈ ws))
  have hsub : sub.Sublist roots := List.filter_sublist
  have hp' : ws.Perm sub := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hrnd)).2 ?_
    intro x
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hrin x hx, hx⟩, fun h => h.2⟩
  have hz : C.gates.length ≤ 9 := hs
  exact impossibleRoot (by omega) hsub (Run.perm hp' hrun)


def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩,
    ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [0, 13]⟩,
    ⟨.or, [1, 14]⟩, ⟨.and, [10, 15]⟩], 16⟩

lemma witness_legal : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    ((combineWords 17213015890105264832 17213015889532733632) : Nat).testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.L_meta_115432_aux

theorem PEqualNP.Outside.L_meta_115432 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit ((317 * 1000000000000000000 + 524098861467636644) * 1000000000000000000 + 62225697186302144) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit ((317 * 1000000000000000000 + 524098861467636644) * 1000000000000000000 + 62225697186302144) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  by_cases hs : 10 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_115432_aux.witness, PEqualNP.Outside.L_meta_115432_aux.witness_legal, Nat.le_trans (by decide) hs,
      PEqualNP.Outside.L_meta_115432_aux.witness_eval⟩
  · obtain ⟨C, hfan, hsize, hrep⟩ := h
    exact False.elim (PEqualNP.Outside.L_meta_115432_aux.rulesOut C hfan (by omega) hrep)
