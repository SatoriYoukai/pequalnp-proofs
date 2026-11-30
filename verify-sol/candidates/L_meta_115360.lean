import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115360_aux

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
def target : Nat := (combineWords 16927599439083399680 16927599438510735360)
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (122, 14), (103, 41), (86, 23), (124, 14), (17, 49), (11, 27), (21, 85),
  (40, 41), (86, 118), (17, 19), (69, 85), (11, 75), (22, 30), (114, 118),
  (103, 54), (11, 15), (11, 43), (122, 81), (65, 73), (108, 110), (116, 117),
  (33, 49), (29, 45), (29, 73), (29, 27), (74, 75), (102, 110), (122, 19),
  (86, 14), (60, 41), (116, 118), (86, 54), (102, 118), (39, 14), (103, 81),
  (58, 54), (25, 81), (13, 14), (11, 73), (22, 19), (90, 94), (108, 77),
  (35, 43), (60, 54), (29, 49), (11, 19), (11, 41), (76, 78), (106, 110),
  (86, 85), (18, 19), (37, 45), (13, 77), (92, 93), (13, 15), (13, 45),
  (56, 49), (17, 81), (38, 54), (42, 43), (50, 54), (11, 14), (29, 57),
  (29, 89), (50, 19), (67, 19), (22, 23), (22, 54), (25, 27), (86, 94),
  (7, 19), (25, 49), (28, 14), (39, 54), (12, 14), (25, 57), (25, 89)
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
  if i < 416 then
    if i < 208 then
      if i < 96 then
        if i < 48 then
          if i < 16 then
            ([(combineWords 12297829382473034410 12297829382473034410), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18446744069414584320 18446744069414584320), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18446744073709551615 0), (combineWords 13889313184910721216 13889313184910721216), (combineWords 18446744073709551615 18446744069414584320), (combineWords 18446744072277895850 18446744069414584320), (combineWords 12297829382473034410 0), (combineWords 17216961135462248174 14757395258967641292), (combineWords 18446742978492890880 18446742978492890880), (combineWords 18446744073709551615 14757395258967641292), (combineWords 14757170082422194176 14757170082422194176), (combineWords 18446742978476179200 18446742978476179200)] : List Nat).getD (i - 0) 0
          else
            if i < 32 then
              ([(combineWords 12297641735351828480 12297641735351828480), (combineWords 12297829382473034410 12297829379609722880), (combineWords 18085043209519168250 17361641481138401520), (combineWords 18446462598732840960 18446462598732840960), (combineWords 3689348814741910323 3689348814741910323), (combineWords 6148914691236517205 6148914691236517205), (combineWords 12297828652328593920 12297828652328593920), (combineWords 18446462601596108800 18446462601596108800), (combineWords 4294967295 4294967295), (combineWords 281470681808895 281470681808895), (combineWords 71777214294589695 71777214294589695), (combineWords 14468034567615334600 14468034567615334600), (combineWords 18085043209519168250 18085043209519168250), (combineWords 1085102592571150095 1085102592571150095), (combineWords 12297829379609722880 12297829379609722880), (combineWords 17294086455919964160 17294086455919964160)] : List Nat).getD (i - 16) 0
            else
              ([(combineWords 17361641481122672640 17361641481122672640), (combineWords 18446744072850558156 18446744072850558156), (combineWords 18446744073692839680 18446744073692839680), (combineWords 9838263505978427528 9838263505978427528), (combineWords 17361641477096079360 17361641477096079360), (combineWords 18446744072277895850 18446744072277895850), 18446744073709551615, (combineWords 18084767257870336000 18084767257870336000), (combineWords 18422817605466914560 18422817605466914560), (combineWords 18446742974197923840 18446742974197923840), (combineWords 18446744073709551615 12297829379609722880), (combineWords 18446744073709551615 13889313184910721216), (combineWords 14757394382794312704 14757394382794312704), (combineWords 14757395255531667456 14757395255531667456), (combineWords 18085043205308416000 18085043205308416000), (combineWords 14468025737162571968 14468025737162571968)] : List Nat).getD (i - 32) 0
        else
          if i < 64 then
            ([(combineWords 16204198715729174752 16204198715729174752), (combineWords 17216961131453612032 17216961131453612032), (combineWords 17216961135462248174 17216961135462248174), (combineWords 17361640450346250240 17361640450346250240), (combineWords 18446742978492890880 18446462603027742720), (combineWords 14699973487531969536 14699973487531969536), (combineWords 16927600444109941482 13889313184910721216), (combineWords 17149969068787297792 17149969068787297792), (combineWords 17216698429492559872 17216698429492559872), (combineWords 17216961134889585868 17216961134889585868), (combineWords 18014673391583296000 18014673391583296000), (combineWords 18374966859414961920 0), (combineWords 18446726485818470400 18446726485818470400), (combineWords 18446744073692839680 18446744069414584320), (combineWords 18446744073709551615 14757170082422194176), (combineWords 14757382013288497344 14757382013288497344)] : List Nat).getD (i - 48) 0
          else
            if i < 80 then
              ([(combineWords 18085032171453214960 18085032171453214960), (combineWords 18446744073709551615 17361641481138401520), (combineWords 17216961135462248174 0), (combineWords 18085043209350738160 18085043209350738160), (combineWords 18085043209519168250 0), (combineWords 18446727516610621680 18446727516610621680), (combineWords 18446742978492825600 18446742978492825600), (combineWords 18446742978492890880 0), (combineWords 18446744073709551615 18446462603027742720), (combineWords 12249977906276641280 12249977906276641280), (combineWords 18374966855136706560 18374966855136706560), (combineWords 18422818335611355050 18422818335611355050), (combineWords 18446650245854003200 18446650245854003200), (combineWords 17361376567555522560 17361376567555522560), (combineWords 17361641480329937088 17361641480329937088), (combineWords 17361641481138401520 13889313184910721216)] : List Nat).getD (i - 64) 0
            else
              ([(combineWords 17578661999652631539 17578661999652631539), (combineWords 18446462603027742720 0), (combineWords 18446650250148948650 18446650250148948650), (combineWords 18446744073456906480 18446744073456906480), (combineWords 17348130476094714048 17348130476094714048), (combineWords 17361588498421825728 17361588498421825728), (combineWords 18432388630850633676 18432388630850633676), (combineWords 18446687779573189836 18446687779573189836), (combineWords 18446744072277895850 0), (combineWords 18446744073703980970 18446744069414584320), (combineWords 18446744073709486080 18446744073709486080), (combineWords 18446744073709551615 18374966855136706560), (combineWords 4294967295 0), (combineWords 11574427654092267680 11574427654092267680), (combineWords 12297829382473034410 12297829381900372104), (combineWords 14757395258967641292 0)] : List Nat).getD (i - 80) 0
      else
        if i < 144 then
          if i < 112 then
            ([(combineWords 16204198715729174752 13889313184910721216), (combineWords 17361641481138401520 0), (combineWords 18229723555195321596 18229723555195321596), (combineWords 18374686483949813760 18374686483949813760), (combineWords 18422818335611355050 0), (combineWords 18442521884633399280 18442521884633399280), (combineWords 18446650250148948650 0), (combineWords 18446744069414584320 0), (combineWords 18446744073709551615 6148914691236517205), (combineWords 18446744073709551615 12297829382473034410), (combineWords 18446744073709551615 18374966859414961920), (combineWords 18446744073709551615 18446462598732840960), (combineWords 17216961135462248174 17216961134889585868), (combineWords 18085043209519168250 18085043209350738160), (combineWords 18446744073709551615 14757395255531667456), (combineWords 18446744073709551615 17361641477096079360)] : List Nat).getD (i - 96) 0
          else
            if i < 128 then
              ([(combineWords 6148914691236517205 18446744073709551615), (combineWords 12249977906276641280 0), (combineWords 12297829381900372104 12297829381900372104), (combineWords 13889313181676863488 13889313181676863488), (combineWords 14757395257822316680 14757395257822316680), (combineWords 16927600443031988906 16927600443031988906), (combineWords 17361640450330521600 17361640450330521600), (combineWords 18082228416801733360 17361641481138401520), (combineWords 18446462603027742720 18446462602168762368), (combineWords 18446649520004508160 18446462603027742720), (combineWords 18446650250148948650 18446462603027742720), (combineWords 18446742978487320320 18446742978487320320), (combineWords 18446744071705233544 18446744071705233544), (combineWords 18446744073709551615 18446744072850558156), 4294967295, 12297829382473034410] : List Nat).getD (i - 112) 0
            else
              ([(combineWords 868082074056920076 868082074056920076), (combineWords 4557430888798830399 4557430888798830399), (combineWords 4919131752989213764 14757395258967641292), (combineWords 5787213827046133840 17361641481138401520), (combineWords 9838263505978427528 0), (combineWords 11574427654092267680 0), (combineWords 12297641735351828480 0), (combineWords 12297829379609722880 0), (combineWords 12297829382473034410 12297829382472990720), (combineWords 14468034567615334600 13889313184910721216), (combineWords 16927600444109941482 16927600444109941482), (combineWords 17072280789786094828 14757395258967641292), (combineWords 17207390840222969548 14757395258967641292), (combineWords 17216923606038006988 14757395258967641292), (combineWords 17216961134889585868 14757395258967641292), (combineWords 17940362863843014904 17361641481138401520)] : List Nat).getD (i - 128) 0
        else
          if i < 176 then
            if i < 160 then
              ([(combineWords 18084767256522915840 18084767256522915840), (combineWords 18085032171453214960 17361641481138401520), (combineWords 18085043208171727530 18085043208171727530), (combineWords 18085043209350738160 17361641481138401520), (combineWords 18422817605466914560 18374966859414961920), (combineWords 18422818335611355050 18374966859414961920), (combineWords 18446744069414584320 18446744073709551615), (combineWords 18446744072266754560 18446744069414584320), (combineWords 18446744073709551615 14757382013288497344), (combineWords 18446744073709551615 18446742974197923840), 14757395258967641292, (combineWords 1431655765 4294967295), (combineWords 3435973836 3435973836), (combineWords 71777214277877760 71777214277877760), (combineWords 4557430888798830399 0), (combineWords 6148914689804861440 6148914689804861440)] : List Nat).getD (i - 144) 0
            else
              ([(combineWords 6148914689804861440 18446744069414584320), (combineWords 9259542123273814144 9259542123273814144), (combineWords 9838113388281462784 9838113388281462784), (combineWords 12297828652328593920 0), (combineWords 12297829382472990720 12297829382472990720), (combineWords 12297829382473034410 9259542123273814144), (combineWords 12297829382473034410 9838113388281462784), (combineWords 12297829382473034410 9838263505978427528), (combineWords 12297829382473034410 12297829381900337152), (combineWords 13835269164735971328 13835269164735971328), (combineWords 13889101254044418048 13889101254044418048), (combineWords 13889312360277000192 13889312360277000192), (combineWords 13889313184898138112 13889313184898138112), (combineWords 13889313184910721216 0), (combineWords 14738254668489084040 14738254668489084040), (combineWords 14757170078986272768 14757170078986272768)] : List Nat).getD (i - 160) 0
          else
            if i < 192 then
              ([(combineWords 14757320200119158920 14757320200119158920), (combineWords 14757381188654776320 14757381188654776320), (combineWords 14757395258954271744 14757395258954271744), (combineWords 14757395258963184776 14757395258963184776), (combineWords 14757395258967588864 14757395258967588864), (combineWords 14757395258967641292 9838263505978427528), (combineWords 14757395258967641292 14757170082422194176), (combineWords 14757395258967641292 14757395255531667456), (combineWords 14757451553104003071 14757451553104003071), (combineWords 15987178197214944733 15987178197214944733), (combineWords 16204198715190198464 16204198715190198464), (combineWords 16861734294521965056 16861734294521965056), (combineWords 16909585770718358186 16909585770718358186), (combineWords 16927342153366634496 16927342153366634496), (combineWords 16927600440168677376 16927600440168677376), (combineWords 16927600444109941482 0)] : List Nat).getD (i - 176) 0
            else
              ([(combineWords 17216698428347252736 17216698428347252736), (combineWords 17216886076613765802 14757170082422194176), (combineWords 17216961134316923562 17216961134316923562), (combineWords 17348130476082130944 17348130476082130944), (combineWords 17361376563513262080 17361376563513262080), (combineWords 17361641479790960800 17361641479790960800), (combineWords 17361641480317353984 17361641480317353984), (combineWords 17361641481133158560 17361641481133158560), (combineWords 17361641481138401520 17361641477096079360), (combineWords 17361641481138401520 17361641480329937088), (combineWords 17361641481138401520 17361641481122672640), (combineWords 18229723550950883328 18229723550950883328), (combineWords 18229723554386857164 18229723554386857164), (combineWords 18229723555195321596 14757395258967641292), (combineWords 18374966859414961920 18374966855136706560), (combineWords 18374966859414961920 18374966858559310848)] : List Nat).getD (i - 192) 0
    else
      if i < 304 then
        if i < 256 then
          if i < 224 then
            ([(combineWords 18374966859414961920 18374966859163299840), (combineWords 18422817605466914560 0), (combineWords 18429010879589711808 18429010879589711808), (combineWords 18432387754663935744 18432387754663935744), (combineWords 18432388626559008768 18432388626559008768), (combineWords 18432388629994982604 18432388629994982604), (combineWords 18432388630837264128 18432388630837264128), (combineWords 18432388630850633676 14757395258967641292), (combineWords 18442520853825519360 18442520853825519360), (combineWords 18442521880339415040 18442521880339415040), (combineWords 18442521884617670400 18442521884617670400), (combineWords 18446462602168762368 18446462602168762368), (combineWords 18446462602741415936 18446462602168762368), (combineWords 18446462603011031040 18446462603011031040), (combineWords 18446462603022172160 18446462603022172160), (combineWords 18446462603027742720 14757170082422194176)] : List Nat).getD (i - 208) 0
          else
            if i < 240 then
              ([(combineWords 18446462603027742720 18446462598732840960), (combineWords 18446462603027742720 18446462601596108800), (combineWords 18446650248717314730 18446650248717314730), (combineWords 18446673709260324864 18446673709260324864), (combineWords 18446674533894045888 18446674533894045888), (combineWords 18446687775278235648 18446687775278235648), (combineWords 18446687778714209484 18446687778714209484), (combineWords 18446687779573189836 14757395258967641292), (combineWords 18446727512315658240 18446727512315658240), (combineWords 18446742978492890880 18446742978492825600), (combineWords 18446744069414584320 14757395255531667456), (combineWords 18446744069414584320 17361641477096079360), (combineWords 18446744069414584320 18446462598732840960), (combineWords 18446744069414649855 18446744069414649855), (combineWords 18446744069667229455 18446744069667229455), (combineWords 18446744070273577779 18446744070273577779)] : List Nat).getD (i - 224) 0
            else
              ([(combineWords 18446744070475693887 18446744069414584320), (combineWords 18446744071570489472 18446744071570489472), (combineWords 18446744071705198592 18446744071705198592), (combineWords 18446744071705233544 18446744069414584320), (combineWords 18446744072109465760 18446744069414584320), (combineWords 18446744072109465760 18446744072109465760), (combineWords 18446744072266754560 18446744072266754560), (combineWords 18446744072277852160 18446744069414584320), (combineWords 18446744072277852160 18446744072277852160), (combineWords 18446744072277895680 18446744069414584320), (combineWords 18446744072277895850 18446744071570489472), (combineWords 18446744072277895850 18446744071705198592), (combineWords 18446744072635858944 18446744072635858944), (combineWords 18446744072648442048 18446744072648442048), (combineWords 18446744072837188608 18446744072837188608), (combineWords 18446744072850505728 18446744072850505728)] : List Nat).getD (i - 240) 0
        else
          if i < 272 then
            ([(combineWords 18446744072850558156 14757395258967641292), (combineWords 18446744073423220462 18446744072850558156), (combineWords 18446744073441177600 18446744073441177600), (combineWords 18446744073692774400 18446744073692774400), (combineWords 18446744073703980800 18446744069414584320), (combineWords 18446744073703980970 18446744073703980970), (combineWords 18446744073709551615 9259542123273814144), (combineWords 18446744073709551615 9838113388281462784), (combineWords 18446744073709551615 9838263505978427528), (combineWords 18446744073709551615 13835269164735971328), (combineWords 18446744073709551615 13889101254044418048), (combineWords 18446744073709551615 13889313181676863488), (combineWords 18446744073709551615 14757395258967588864), (combineWords 18446744073709551615 17216961131453612032), (combineWords 18446744073709551615 17361641480329937088), (combineWords 18446744073709551615 18085043205308416000)] : List Nat).getD (i - 256) 0
          else
            if i < 288 then
              ([(combineWords 18446744073709551615 18446462602168762368), (combineWords 18446744073709551615 18446650245854003200), (combineWords 18446744073709551615 18446744072277895850), (combineWords 18446744073709551615 18446744072648442048), (combineWords 18446744073709551615 18446744072850505728), (combineWords 18446744073709551615 18446744073456906480), (combineWords 18446744073709551615 18446744073692839680), (combineWords 18446744073709551615 18446744073709486080), 281470681808895, 71777214294589695, 1085102592571150095, 3689348814741910323, 6148914691236517205, 17361641481138401520, 18374966859414961920, 18446462603027742720] : List Nat).getD (i - 272) 0
            else
              ([18446744069414584320, (combineWords 65535 65535), (combineWords 16711935 16711935), (combineWords 252645135 252645135), (combineWords 858993459 858993459), (combineWords 1431655765 1431655765), (combineWords 2863311530 0), (combineWords 2863311530 2863311530), (combineWords 4042322160 4042322160), (combineWords 4278255360 4278255360), (combineWords 4294901760 4294901760), (combineWords 4294967295 18446744073709551615), (combineWords 1095216660735 1095216660735), (combineWords 16557098929935 16557098929935), (combineWords 56294136361779 56294136361779), (combineWords 93823560602965 93823560602965)] : List Nat).getD (i - 288) 0
      else
        if i < 352 then
          if i < 320 then
            ([(combineWords 187647121205930 187647121205930), (combineWords 225176545447116 225176545447116), (combineWords 264913582878960 264913582878960), (combineWords 280375465148160 280375465148160), (combineWords 280379743338240 280379743338240), (combineWords 281470681743360 281470681743360), (combineWords 281470681808895 0), (combineWords 281470681808895 18446744073709551615), (combineWords 281474976710655 0), (combineWords 281474976710655 281474976710655), (combineWords 4222189076152335 4222189076152335), (combineWords 14355442858917939 14355442858917939), (combineWords 23925738098196565 23925738098196565), (combineWords 47851476196393130 47851476196393130), (combineWords 57421771435671756 57421771435671756), (combineWords 67555025218437360 67555025218437360)] : List Nat).getD (i - 304) 0
          else
            if i < 336 then
              ([(combineWords 71776119077928960 71776119077928960), (combineWords 71776119077928960 18446462603027742720), (combineWords 71776123356119040 71776123356119040), (combineWords 71777214277877760 18446744069414584320), (combineWords 71777214294589695 0), (combineWords 71777214294589695 18446744073709551615), (combineWords 71777218572845055 0), (combineWords 71777218572845055 71777218572845055), (combineWords 72057589759737855 72057589759737855), (combineWords 217020518514230019 217020518514230019), (combineWords 361700864190383365 361700864190383365), (combineWords 723401728380766730 723401728380766730), (combineWords 1080880403494997760 1080880403494997760), (combineWords 1085086035472220160 1085086035472220160), (combineWords 1085102592318504960 1085102592318504960), (combineWords 1085102592571150095 0)] : List Nat).getD (i - 320) 0
            else
              ([(combineWords 1085102592571150095 18446744073709551615), (combineWords 1085102596613472255 0), (combineWords 1085102596613472255 1085102596613472255), (combineWords 1085367506154029055 1085367506154029055), (combineWords 1152640029898506240 1152640029898506240), (combineWords 1152657617789587455 1152657617789587455), (combineWords 1229782938247303441 1229782938247303441), (combineWords 2459565876494606882 2459565876494606882), (combineWords 3472328296227680304 3472328296227680304), (combineWords 3674993371882992384 3674993371882992384), (combineWords 3689292520605548544 3689292520605548544), (combineWords 3689348813882916864 3689348813882916864), (combineWords 3689348814741910323 0), (combineWords 3689348814741910323 18446744073709551615), (combineWords 3689348818177884159 0), (combineWords 3689348818177884159 3689348818177884159)] : List Nat).getD (i - 336) 0
        else
          if i < 384 then
            if i < 368 then
              ([(combineWords 3689573991287357439 0), (combineWords 3689573991287357439 3689573991287357439), (combineWords 3746770586177582079 3746770586177582079), (combineWords 4919131752989213764 4919131752989213764), (combineWords 4919131755279862988 4919131755279862988), (combineWords 5787213827046133840 5787213827046133840), (combineWords 5787213829741015280 5787213829741015280), (combineWords 5787390436101386480 5787390436101386480), (combineWords 6124988953138320640 6124988953138320640), (combineWords 6125175870115086080 6125175870115086080), (combineWords 6148820867675914240 6148820867675914240), (combineWords 6148914691236517205 0), (combineWords 6148914694099828735 0), (combineWords 6148914694099828735 6148914694099828735), (combineWords 6149102338357723135 6149102338357723135), (combineWords 6196766167432910335 6196766167432910335)] : List Nat).getD (i - 352) 0
            else
              ([(combineWords 6872316419617283935 6872316419617283935), (combineWords 8608480567731124087 8608480567731124087), (combineWords 9799982325021313024 9799982325021313024), (combineWords 9838263503687778304 9838263503687778304), (combineWords 11529390970613309440 11529390970613309440), (combineWords 11574251045037015040 11574251045037015040), (combineWords 11574427651397386240 11574427651397386240), (combineWords 12153149036796881064 12153149036796881064), (combineWords 12249790989299875840 12249790989299875840), (combineWords 12249977903424471040 12249977903424471040), (combineWords 12288259087233755784 12288259087233755784), (combineWords 12295014589755599520 12295014589755599520), (combineWords 12297641732488560640 12297641732488560640), (combineWords 12297791853048793224 12297791853048793224), (combineWords 12297818344407081120 12297818344407081120), (combineWords 12297829236444146312 12297829236444146312)] : List Nat).getD (i - 368) 0
          else
            if i < 400 then
              ([(combineWords 12297829339523361440 12297829339523361440), (combineWords 12297829382304604320 12297829382304604320), (combineWords 12297829382461893120 12297829382461893120), (combineWords 12297829382473034240 12297829382473034240), (combineWords 12297829382473034410 9838263503687778304), (combineWords 12297829382473034410 11574427651397386240), (combineWords 12297829382473034410 11574427654092267680), (combineWords 12297829382473034410 12249977903424471040), (combineWords 12297829382473034410 12249977906276641280), (combineWords 12297829382473034410 12297641732488560640), (combineWords 12297829382473034410 12297641735351828480), (combineWords 12297829382473034410 12297828652328593920), (combineWords 12297829382473034410 18446744073709551615), (combineWords 12297829383904690175 0), (combineWords 12297829383904690175 12297829383904690175), (combineWords 12297829747545254655 12297829747545254655)] : List Nat).getD (i - 384) 0
            else
              ([(combineWords 12297923206033637375 0), (combineWords 12297923206033637375 12297923206033637375), (combineWords 12321567108377804800 12321567108377804800), (combineWords 12321755117702348800 12321755117702348800), (combineWords 12321755120571230975 0), (combineWords 12321755120571230975 12321755120571230975), (combineWords 12659530246663417775 0), (combineWords 12659530246663417775 12659530246663417775), (combineWords 13527612320720337851 0), (combineWords 13527612320720337851 13527612320720337851), (combineWords 13889313184910721216 14757395258967641292), (combineWords 13889313184910721216 17361641481138401520), (combineWords 13889313185112837324 13889313185112837324), (combineWords 13889313185719185648 13889313185719185648), (combineWords 13889366167627297008 13889366167627297008), (combineWords 13902824189954408688 13902824189954408688)] : List Nat).getD (i - 400) 0
  else
    if i < 624 then
      if i < 512 then
        if i < 464 then
          if i < 432 then
            ([(combineWords 14468034567480590528 14468034567480590528), (combineWords 14468034567615332544 14468034567615332544), (combineWords 14468034567615334600 14468025737162571968), (combineWords 14699749187159851008 14699749187159851008), (combineWords 14699973484109365248 14699973484109365248), (combineWords 14699973487531969536 0), (combineWords 14700029562624999168 14700029562624999168), (combineWords 14754017507706719424 14754017507706719424), (combineWords 14756269341880667336 14756269341880667336), (combineWords 14757170082422194176 0), (combineWords 14757390843741259976 14757390843741259976), (combineWords 14757394966909865096 14757394966909865096), (combineWords 14757395207428033728 14757395207428033728), (combineWords 14757395255531667456 0), (combineWords 14757395255531667456 18446744069414584320), (combineWords 14757395257822316680 14757395255531667456)] : List Nat).getD (i - 416) 0
          else
            if i < 448 then
              ([(combineWords 14757395258765525184 14757395258765525184), (combineWords 14757395258900269256 14757395258900269256), (combineWords 14757395258967638208 14757395258967638208), (combineWords 14757395258967641088 14757395258967641088), (combineWords 14757395258967641292 13889313184910721216), (combineWords 14757395258967641292 14468034567615334600), (combineWords 14757395258967641292 14699973487531969536), (combineWords 14757395258967641292 14757382013288497344), (combineWords 14757395258967641292 14757394382794312704), (combineWords 14757395258967641292 18446744073709551615), (combineWords 14757395259826634751 0), (combineWords 14757395259826634751 14757395259826634751), (combineWords 14757395478010973439 14757395478010973439), (combineWords 14757398570387427279 14757398570387427279), (combineWords 14771525306237779968 14771525306237779968), (combineWords 14771750701826559231 14771750701826559231)] : List Nat).getD (i - 432) 0
            else
              ([(combineWords 14829735431805717965 14829735431805717965), (combineWords 14974415777431342284 14974415777431342284), (combineWords 14974415777481871311 14757395258967641292), (combineWords 14974415777481871311 14974415777481871311), (combineWords 15046755950319947984 15046755950319947984), (combineWords 16195191379033383104 16195191379033383104), (combineWords 16204163393918124224 16204163393918124224), (combineWords 16927554084232937664 16927554084232937664), (combineWords 16927600443402535104 16927600443402535104), (combineWords 16927600444109941482 14468025737162571968), (combineWords 16927600444109941482 16927600443402535104), (combineWords 17072280789247118540 17072280789247118540), (combineWords 17072280789786094828 17072280789786094828), (combineWords 17197820544983690922 0), (combineWords 17197820544983690922 17197820544983690922), (combineWords 17207390839652535500 17207390839652535500)] : List Nat).getD (i - 448) 0
        else
          if i < 480 then
            ([(combineWords 17207390840222969548 17207390840222969548), (combineWords 17216886072605147136 17216886072605147136), (combineWords 17216886076613765802 0), (combineWords 17216886076613765802 17216886076613765802), (combineWords 17216923605465353420 17216923605465353420), (combineWords 17216923606038006988 17216923606038006988), (combineWords 17216956720235866858 14757382013288497344), (combineWords 17216961134316923562 0), (combineWords 17216961134316923562 14757395255531667456), (combineWords 17216961134316923562 17216961131453612032), (combineWords 17216961135462248174 12297829382473034410), (combineWords 17216961135462248174 17216961131453612032), (combineWords 17293822573129236480 17293822573129236480), (combineWords 17294086451893370880 17294086451893370880), (combineWords 17294086455919964160 0), (combineWords 17294102948594384640 17294102948594384640)] : List Nat).getD (i - 464) 0
          else
            if i < 496 then
              ([(combineWords 17316604797659443280 17316604797659443280), (combineWords 17339123139398922400 17339123139398922400), (combineWords 17348077699536568512 17348077699536568512), (combineWords 17348129651460993024 17348129651460993024), (combineWords 17348130475289395392 17348130475289395392), (combineWords 17348130476094714048 13889313184910721216), (combineWords 17357137812790505696 17357137812790505696), (combineWords 17361376567555522560 0), (combineWords 17361553176610775200 17361553176610775200), (combineWords 17361587673788104704 17361587673788104704), (combineWords 17361588497613373632 17361588497613373632), (combineWords 17361588498421825728 13889313184910721216), (combineWords 17361623820232876256 17361623820232876256), (combineWords 17361641137541017760 17361641137541017760), (combineWords 17361641274979971264 17361641274979971264), (combineWords 17361641477096079360 0)] : List Nat).getD (i - 480) 0
            else
              ([(combineWords 17361641477096079360 18446744069414584320), (combineWords 17361641479790960800 17361641477096079360), (combineWords 17361641480329937088 13889313184910721216), (combineWords 17361641480868913376 17361641480329937088), (combineWords 17361641480868913376 17361641480868913376), (combineWords 17361641481133158560 17361641481122672640), (combineWords 17361641481135255744 17361641481135255744), (combineWords 17361641481138339840 17361641481138339840), (combineWords 17361641481138389184 17361641481138389184), (combineWords 17361641481138401280 17361641481138401280), (combineWords 17361641481138401520 11574427654092267680), (combineWords 17361641481138401520 16204198715729174752), (combineWords 17361641481138401520 17294086455919964160), (combineWords 17361641481138401520 17348130476094714048), (combineWords 17361641481138401520 17361376567555522560), (combineWords 17361641481138401520 17361588498421825728)] : List Nat).getD (i - 496) 0
      else
        if i < 560 then
          if i < 528 then
            ([(combineWords 17361641481138401520 17361640450346250240), (combineWords 17361641481138401520 17578661999652631539), (combineWords 17361641481138401520 18446744073709551615), (combineWords 17361641481139384575 17361641481139384575), (combineWords 17361641481188930547 17361641481188930547), (combineWords 17361641481391046655 0), (combineWords 17361641481391046655 17361641481391046655), (combineWords 17361641545562910975 17361641545562910975), (combineWords 17361644792558187507 17361644792558187507), (combineWords 17361658038237331455 17361658038237331455), (combineWords 17362485918953631987 17362485918953631987), (combineWords 17364456273855836410 17364456273855836410), (combineWords 17365863670214553855 17365863670214553855), (combineWords 17433981653976478193 17433981653976478193), (combineWords 17506321826814554866 17506321826814554866), (combineWords 17577817561837401072 17577817561837401072)] : List Nat).getD (i - 512) 0
          else
            if i < 544 then
              ([(combineWords 17578658688232845552 17578658688232845552), (combineWords 17578661999602102512 17578661999602102512), (combineWords 17578661999652631539 17361641481138401520), (combineWords 17723342345328784885 17723342345328784885), (combineWords 17940354033390252272 17940354033390252272), (combineWords 17940362863708270832 17940362863708270832), (combineWords 17940362863843014904 17940362863843014904), (combineWords 18062524867779689130 0), (combineWords 18062524867779689130 18062524867779689130), (combineWords 18082217421685453040 18082217421685453040), (combineWords 18082228416633958640 18082228416633958640), (combineWords 18082228416801733360 18082228416801733360), (combineWords 18084954900780810240 18084954900780810240), (combineWords 18084954904991541930 0), (combineWords 18084954904991541930 18084954904991541930), (combineWords 18085031140661063680 18085031140661063680)] : List Nat).getD (i - 528) 0
            else
              ([(combineWords 18085032171284787440 18085032171284787440), (combineWords 18085043208171727530 0), (combineWords 18085043208171727530 17361641477096079360), (combineWords 18085043208171727530 18085043205308416000), (combineWords 18085043209249680106 17361641480329937088), (combineWords 18085043209519165680 18085043209519165680), (combineWords 18085043209519168250 12297829382473034410), (combineWords 18085043209519168250 13889313184910721216), (combineWords 18085043209519168250 18085032171453214960), (combineWords 18085043209519168250 18085043205308416000), (combineWords 18158790778715962368 18158790778715962368), (combineWords 18216212550151634124 18216212550151634124), (combineWords 18226345803934399728 18226345803934399728), (combineWords 18229445395933298688 18229445395933298688), (combineWords 18229670572478745804 18229670572478745804), (combineWords 18229710309516177648 18229710309516177648)] : List Nat).getD (i - 544) 0
        else
          if i < 592 then
            if i < 576 then
              ([(combineWords 18229723554993205488 18229723554993205488), (combineWords 18229723555195321596 0), (combineWords 18229723555195321596 17361641481138401520), (combineWords 18302908165848628736 18302908165848628736), (combineWords 18374123533996261376 18374123533996261376), (combineWords 18374403896593350656 18374403896593350656), (combineWords 18374403900871474942 0), (combineWords 18374403900871474942 18374403900871474942), (combineWords 18374686479671623680 18374686479671623680), (combineWords 18374686483949813760 0), (combineWords 18374873400926579200 18374873400926579200), (combineWords 18374910784321932288 18374910784321932288), (combineWords 18374948167717285376 18374948167717285376), (combineWords 18374950366740541440 18374950366740541440), (combineWords 18374961361856821760 18374961361856821760), (combineWords 18374966855136706560 0)] : List Nat).getD (i - 560) 0
            else
              ([(combineWords 18374966857988876800 18374966855136706560), (combineWords 18374966857988876800 18374966857988876800), (combineWords 18374966858559310848 18374966858559310848), (combineWords 18374966859129744896 18374966858559310848), (combineWords 18374966859129744896 18374966859129744896), (combineWords 18374966859163299840 18374966859163299840), (combineWords 18374966859331074560 18374966859163299840), (combineWords 18374966859331074560 18374966859331074560), (combineWords 18374966859414896640 18374966859414896640), (combineWords 18374966859414961920 12249977906276641280), (combineWords 18374966859414961920 14699973487531969536), (combineWords 18374966859414961920 17149969068787297792), (combineWords 18374966859414961920 17294086455919964160), (combineWords 18374966859414961920 18014673391583296000), (combineWords 18374966859414961920 18374686483949813760), (combineWords 18374966859414961920 18446744073709551615)] : List Nat).getD (i - 576) 0
          else
            if i < 608 then
              ([(combineWords 18374966859431673855 0), (combineWords 18374966859431673855 18374966859431673855), (combineWords 18374967954631622655 18374967954631622655), (combineWords 18376374255773679365 18376374255773679365), (combineWords 18379188984066604800 18379188984066604800), (combineWords 18379189048491114255 18379189048491114255), (combineWords 18379752007034601233 18379752007034601233), (combineWords 18389322083230547712 18389322083230547712), (combineWords 18389322302273879859 0), (combineWords 18389322302273879859 18389322302273879859), (combineWords 18398892597513158485 18398892597513158485), (combineWords 18413247456256524032 18413247456256524032), (combineWords 18413248040372076424 18413248040372076424), (combineWords 18420002855699152640 18420002855699152640), (combineWords 18420003542893920160 18420003542893920160), (combineWords 18422537230001766400 18422537230001766400)] : List Nat).getD (i - 592) 0
            else
              ([(combineWords 18422724877122972330 0), (combineWords 18422724877122972330 18422724877122972330), (combineWords 18422817605455773440 18422817605455773440), (combineWords 18422818331321958400 18422818331321958400), (combineWords 18422818334185269930 0), (combineWords 18422818334185269930 18374966855136706560), (combineWords 18422818334185269930 18422818334185269930), (combineWords 18422818335600213760 18422818335600213760), (combineWords 18422818335611355050 12297829382473034410), (combineWords 18422818335611355050 18422818331321958400), (combineWords 18432107379212156928 18432107379212156928), (combineWords 18432332555757604044 18432332555757604044), (combineWords 18432387754677305088 18432387754677305088), (combineWords 18432388630850633676 0), (combineWords 18432388630850633676 18374966859414961920), (combineWords 18441677528422547456 18441677528422547456)] : List Nat).getD (i - 608) 0
    else
      if i < 720 then
        if i < 672 then
          if i < 640 then
            ([(combineWords 18441958921796059136 18441958921796059136), (combineWords 18441958926089912302 0), (combineWords 18441958926089912302 18441958926089912302), (combineWords 18442240478376099840 18442240478376099840), (combineWords 18442505391958978800 18442505391958978800), (combineWords 18442520853841248000 18442520853841248000), (combineWords 18442521884381737200 18442521884381737200), (combineWords 18442521884633399280 0), (combineWords 18442521884633399280 17361641481138401520), (combineWords 18442521884633399280 18374966859414961920), (combineWords 18445055228143861760 18445055228143861760), (combineWords 18445336673056194560 18445336673056194560), (combineWords 18445336677350834170 0), (combineWords 18445336677350834170 18445336677350834170), (combineWords 18445899635894321148 18445899635894321148), (combineWords 18446462598732840960 0)] : List Nat).getD (i - 624) 0
          else
            if i < 656 then
              ([(combineWords 18446462598732840960 18446744069414584320), (combineWords 18446462601596108800 18446462598732840960), (combineWords 18446462602741415936 18446462602741415936), (combineWords 18446462602775101440 18446462602775101440), (combineWords 18446462602943528960 18446462602943528960), (combineWords 18446462603027742720 12297641735351828480), (combineWords 18446462603027742720 17216698429492559872), (combineWords 18446462603027742720 17361376567555522560), (combineWords 18446462603027742720 18084767257870336000), (combineWords 18446462603027742720 18374686483949813760), (combineWords 18446462603027742720 18446744073709551615), (combineWords 18446462603027764565 18446462603027764565), (combineWords 18446462603027808255 0), (combineWords 18446462603027808255 18446462603027808255), (combineWords 18446463698244403455 18446463698244403455), (combineWords 18446468122060719365 18446468122060719365)] : List Nat).getD (i - 640) 0
            else
              ([(combineWords 18446479160126672655 18446479160126672655), (combineWords 18446481367739863313 18446481367739863313), (combineWords 18446518678120772352 18446518678120772352), (combineWords 18446518897164104499 18446518897164104499), (combineWords 18446556061516125440 18446556061516125440), (combineWords 18446556426588345685 18446556426588345685), (combineWords 18446612720724707464 18446612720724707464), (combineWords 18446638524888227840 18446638524888227840), (combineWords 18446639212082995360 18446639212082995360), (combineWords 18446649515709562880 18446649515709562880), (combineWords 18446649520004464640 18446649520004464640), (combineWords 18446649520004508160 0), (combineWords 18446649520004508160 18446649520004508160), (combineWords 18446650248717314730 0), (combineWords 18446650248717314730 18446462598732840960), (combineWords 18446650248717314730 18446650245854003200)] : List Nat).getD (i - 656) 0
        else
          if i < 688 then
            ([(combineWords 18446650250148904960 18446650250148904960), (combineWords 18446650250148948650 12297829382473034410), (combineWords 18446650250148948650 18446650245854003200), (combineWords 18446686903399809024 18446686903399809024), (combineWords 18446686903399861248 18446462603027742720), (combineWords 18446686903399861248 18446686903399861248), (combineWords 18446687779573137408 18446687779573137408), (combineWords 18446687779573189836 0), (combineWords 18446687779573189836 18446462603027742720), (combineWords 18446725304702468096 18446725304702468096), (combineWords 18446725308997431022 0), (combineWords 18446725308997431022 18446725308997431022), (combineWords 18446726485818408960 18446726485818408960), (combineWords 18446726485818470400 18446462603027742720), (combineWords 18446727516357980400 18446727516357980400), (combineWords 18446727516610560000 18446727516610560000)] : List Nat).getD (i - 672) 0
          else
            if i < 704 then
              ([(combineWords 18446727516610621680 0), (combineWords 18446727516610621680 17361641481138401520), (combineWords 18446727516610621680 18446462603027742720), (combineWords 18446738550381608960 18446738550381608960), (combineWords 18446738554676574970 0), (combineWords 18446738554676574970 18446738554676574970), (combineWords 18446740762289765628 18446740762289765628), (combineWords 18446742977061235200 18446742974197923840), (combineWords 18446742978476179200 18374966859414961920), (combineWords 18446742978487320320 18446742978476179200), (combineWords 18446742978492825600 18446462603027742720), (combineWords 18446742978492869120 18446742978492825600), (combineWords 18446742978492887040 18446742978492887040), (combineWords 18446742978492890880 18374966859414961920), (combineWords 18446742978492890880 18446726485818470400), (combineWords 18446742978492890880 18446742974197923840)] : List Nat).getD (i - 688) 0
            else
              ([(combineWords 18446743704342364160 18446743704342364160), (combineWords 18446743707205675690 18446742974197923840), (combineWords 18446743708637331370 0), (combineWords 18446743708637331370 18446743708637331370), (combineWords 18446743850371252224 18446743850371252224), (combineWords 18446743854666219468 0), (combineWords 18446743854666219468 18446743854666219468), (combineWords 18446744004990074880 18446744004990074880), (combineWords 18446744009285042160 0), (combineWords 18446744009285042160 18446744009285042160), (combineWords 18446744069414584320 12297829379609722880), (combineWords 18446744069414584320 17216961131453612032), (combineWords 18446744069414584320 18085043205308416000), (combineWords 18446744069414584320 18374966855136706560), (combineWords 18446744069414584320 18446650245854003200), (combineWords 18446744069414584320 18446742974197923840)] : List Nat).getD (i - 704) 0
      else
        if i < 768 then
          if i < 736 then
            ([(combineWords 18446744069414584575 18446744069414584575), (combineWords 18446744069414606165 18446744069414606165), (combineWords 18446744069414649855 18446744069414584320), (combineWords 18446744069431296255 18446744069431296255), (combineWords 18446744069498799365 18446744069498799365), (combineWords 18446744069667229455 18446744069414584320), (combineWords 18446744069700915473 18446744069700915473), (combineWords 18446744070273577779 18446744069414584320), (combineWords 18446744070273630207 18446744069414584320), (combineWords 18446744070840669440 18446744070840669440), (combineWords 18446744070846240085 18446744070846240085), (combineWords 18446744072277895850 12297829382473034410), (combineWords 18446744072277917695 18446744069414584320), (combineWords 18446744072362110895 18446744069414584320), (combineWords 18446744072564227003 18446744069414584320), (combineWords 18446744072837136384 18446744072837136384)] : List Nat).getD (i - 720) 0
          else
            if i < 752 then
              ([(combineWords 18446744072837188608 18446744069414584320), (combineWords 18446744072850558156 0), (combineWords 18446744072850558156 18446744069414584320), (combineWords 18446744073418763946 18446744069414584320), (combineWords 18446744073423220462 0), (combineWords 18446744073423220462 18446744069414584320), (combineWords 18446744073423220462 18446744073423220462), (combineWords 18446744073441177600 18446744069414584320), (combineWords 18446744073456844800 18446744073456844800), (combineWords 18446744073456906480 0), (combineWords 18446744073456906480 17361641481138401520), (combineWords 18446744073456906480 18446744069414584320), (combineWords 18446744073620093610 18446744069414584320), (combineWords 18446744073625336570 0), (combineWords 18446744073625336570 18446744069414584320), (combineWords 18446744073625336570 18446744073456906480)] : List Nat).getD (i - 736) 0
            else
              ([(combineWords 18446744073625336570 18446744073625336570), (combineWords 18446744073659022588 18446744073659022588), (combineWords 18446744073692774400 18446744069414584320), (combineWords 18446744073692839680 0), (combineWords 18446744073692839680 18374966859414961920), (combineWords 18446744073696182067 18446744069414584320), (combineWords 18446744073703959210 18446744069414584320), (combineWords 18446744073703980970 0), (combineWords 18446744073703980970 18446744073692839680), (combineWords 18446744073706209228 18446744073706209228), (combineWords 18446744073708568560 18446744073708568560), (combineWords 18446744073709486080 0), (combineWords 18446744073709486080 18446462603027742720), (combineWords 18446744073709486080 18446744069414584320), (combineWords 18446744073709529770 0), (combineWords 18446744073709529770 18446744069414584320)] : List Nat).getD (i - 752) 0
        else
          if i < 800 then
            if i < 784 then
              ([(combineWords 18446744073709529770 18446744073709486080), (combineWords 18446744073709529770 18446744073709529770), (combineWords 18446744073709538508 18446744073709538508), (combineWords 18446744073709547760 18446744073709547760), (combineWords 18446744073709551360 0), (combineWords 18446744073709551360 18446744069414584320), (combineWords 18446744073709551360 18446744073709551360), (combineWords 18446744073709551615 1431655765), (combineWords 18446744073709551615 4294967295), (combineWords 18446744073709551615 1095216660735), (combineWords 18446744073709551615 93823560602965), (combineWords 18446744073709551615 281470681743360), (combineWords 18446744073709551615 281470681808895), (combineWords 18446744073709551615 23925738098196565), (combineWords 18446744073709551615 57421771435671756), (combineWords 18446744073709551615 71777214277877760)] : List Nat).getD (i - 768) 0
            else
              ([(combineWords 18446744073709551615 71777214294589695), (combineWords 18446744073709551615 361700864190383365), (combineWords 18446744073709551615 1085102592318504960), (combineWords 18446744073709551615 1085102592571150095), (combineWords 18446744073709551615 1229782938247303441), (combineWords 18446744073709551615 3689348813882916864), (combineWords 18446744073709551615 3689348814741910323), (combineWords 18446744073709551615 4919131752989213764), (combineWords 18446744073709551615 5787213827046133840), (combineWords 18446744073709551615 6124988953138320640), (combineWords 18446744073709551615 6148820867675914240), (combineWords 18446744073709551615 6148914689804861440), (combineWords 18446744073709551615 9838263503687778304), (combineWords 18446744073709551615 11574427651397386240), (combineWords 18446744073709551615 11574427654092267680), (combineWords 18446744073709551615 12249977903424471040)] : List Nat).getD (i - 784) 0
          else
            if i < 816 then
              ([(combineWords 18446744073709551615 12249977906276641280), (combineWords 18446744073709551615 12297641732488560640), (combineWords 18446744073709551615 12297641735351828480), (combineWords 18446744073709551615 14468025737162571968), (combineWords 18446744073709551615 14699749187159851008), (combineWords 18446744073709551615 14699973484109365248), (combineWords 18446744073709551615 14699973487531969536), (combineWords 18446744073709551615 14757170078986272768), (combineWords 18446744073709551615 14757395258765525184), (combineWords 18446744073709551615 17216961135462248174), (combineWords 18446744073709551615 17294086451893370880), (combineWords 18446744073709551615 17294086455919964160), (combineWords 18446744073709551615 17361376563513262080), (combineWords 18446744073709551615 17361376567555522560), (combineWords 18446744073709551615 18085043209519168250), (combineWords 18446744073709551615 18229723550950883328)] : List Nat).getD (i - 800) 0
            else
              ([(combineWords 18446744073709551615 18229723555195321596), (combineWords 18446744073709551615 18374686479671623680), (combineWords 18446744073709551615 18374686483949813760), (combineWords 18446744073709551615 18422818331321958400), (combineWords 18446744073709551615 18422818335611355050), (combineWords 18446744073709551615 18432388626559008768), (combineWords 18446744073709551615 18432388630850633676), (combineWords 18446744073709551615 18442521880339415040), (combineWords 18446744073709551615 18442521884633399280), (combineWords 18446744073709551615 18446650250148948650), (combineWords 18446744073709551615 18446687775278235648), (combineWords 18446744073709551615 18446687779573189836), (combineWords 18446744073709551615 18446727512315658240), (combineWords 18446744073709551615 18446727516610621680), (combineWords 18446744073709551615 18446742978492890880), (combineWords 18446744073709551615 18446744070846240085)] : List Nat).getD (i - 816) 0

def w4_0 := unpackStates codebook 8 [1226402987729031173,119350892004640003,74131294509990151,133983218491001090,85308916682076681,288794441875196162]

def w5_0 := unpackStates codebook 32 [649082417281335814,649082408691401478,1514337578140115718,87296863887230720,73468340739638274,434613878240843027,3824970072788436758,73468357751604494,752670724807850242,3386717940735934727,504404970842620417,2306687507259195905,162717829688394241,144398389713507599,288794447142037510,5838358373586132486,434881042420274440,434881042420269448,1515463477978835968,299545489001483783,226314685982712838,5837210484537300737,98204460405001]

def w5_1 := unpackStates codebook 32 [2596341686494232582,75193418413834689,5838358880394152194,4490373082376188680,10399095816252921937,432893404529316098,9318265427652541506,3761364670536831234,3392686081399000324,288794580336509223,879055496364118278,1514902731966645764,9877807971990307745,261794856773419777,73494746030670337,3687045126588467458,144456097162724412,4]

def w5_2 := unpackStates codebook 32 [1515744952993120262,122464743301645612,99082580665696517,2596608864281692418,14565777338387267894,145583190784999683,2596326306194924553,361371143912883512,577024809337356801,96022588165280804,3677191301048305922,649082615454240514,5630634238819812900,144401005869072897,3049228326920004617,17664252486123456593,72558026598514947,2596608864801785858,72497617883511301,334166911122617096,513]

def w5_3 := unpackStates codebook 32 [649086531943989254,1657662251630642739,134054692403171593,11457793004142477833,5838285045688127749,142233932007540184,142796882128734545,16019591797638814801,5838332324691005701,181358971050853877,665479453400521041,4758340783118566978,3677472776529316148,590376]

def w5_4 := unpackStates codebook 32 [181272255907692550,132912298493858611,158479736651319298,5837115165930227983,611154780957000200,112348136814497828,649082907512078849,10458490848927850276,144467186566693121,2595201488668337161,90956038584467859,288794445600786690,102777987606319652,649082444663032066,82195099853469205,111205762740585474,360723467139678469,73466674376409601,144402177087310082,649082417307325700,9904211704085]

def w5_5 := unpackStates codebook 12 [114562518924066822,4757060431813609809,2595201490589320244,7788141374171382034,144516664589943045,577025304330438148,2254003223462662]

def w6_0 := unpackStates codebook 32 [288794447142616839,288794455681636871,144402173498099462,73468267483301385,216175694219665666,453028922654981,25903420275818759,361173094263489287,361132498316689921,216175754349183489,216200300070175237,13260577871463842053,505531261574643714,433472585171206849,288517361571643911,73468267483432710,361132406981724162,361132506906755585,14269383849649177089,505531261574643714,433473667570073984,649082417331576071,792778099523891,203795596933399811,1443128819862274816,370430973562913536,216175934737809921,809270690054405,116538354153096451,226591762905499392,67240197]

def w6_1 := unpackStates codebook 32 [144402160778576391,433473667536524804,288794447091786759,72902061943097094,288794438503105538,144399961636079366,72902031433991684,216175981982254082,456327491224069,117101321286386947,6194652889939978,5918696895743235,361155523552281859,361132876274139649,216175994867352065,459625992421637,109220013382172935,2523996020376142592,1231175954786091018,504427364734797059,603811520757105153,9585640236093080357,506938636458196993,506938636458197085,2668666457596035185,20555387094762763,109782976186877187,1154901733655511808,6196856141185809,85327625710538247,394242]

def w6_2 := unpackStates codebook 32 [433472585859076103,374931283248349989,2977452209216164609,117945737661072134,6196856141185814,726776103661798659,218167313420059907,361190763826250241,73468327955399682,288794447831238148,433473685152798214,370709158611202853,5909927028633174529,288837530049119748,144402173545875206,73468282489210372,216174461563831298,216205797678514437,1657611858846286112,436570175815438854,288794447142613511,506096414779441174,288794447142584740,288794447142159111,144412086280783622,4]

def w6_3 := unpackStates codebook 32 [288794438619105799,3748122993385277793,9882319668151321089,367928493704545025,144402431814664705,2667259082715178244,85625584738197507,3748122994106696706,73526764978177335,6067476801380234244,288794791561658881,94069834039505716,3748122993737597954,160446457688752463,85079127444898564,5477030274355249922,6990135694666574177,141688572748038644]

def w6_4 := unpackStates codebook 32 [649082417331571207,305209053923130721,10683387363813770834,4828987072394297857,288794770086825730,8589494795955703604,144398386207130113,10607107429021791236,144470553737167105,675825825736700932,10026424552064245797,111504789921137921,360724635286896901,73466678939484673,288794448050324482,675825825735838501,118508678990074420,226591762905499392,464024038932741,253335192834475267,12035592935824491264,1693256513945601]

def w6_5 := unpackStates codebook 32 [144402173495837959,73468267515545348,361132410303611906,361136290772812289,504421880128864769,361182032124051715,144402315282285057,288883494967379252,7868952249557387617,144402625088193025,288794447148091140,361134078864941318,1979537642750465,1586395172143563661,1586395172143563664,1586960321120240530,1586958122096984979,1586395172143563668,1586395172143563670,1586395172143563672,2667824235919704491,536796995680076035,73468426504503555,144399968769542146,288794541699761668,433473667480823046]

def w6_6 := unpackStates codebook 32 [433473667687972871,883559165646154593,288794432866944516,2667824235920958726,228879863833035052,288794924454248961,433473667481216262,2667824235916932389,226593970535334326,125313565077930427,144398579480790017,3748122993226626054,288854022650200374,3545465420917519366,288794709957411329,73522177919493172,3748688147445451010,144447464026669351,86698699484574726,4830112882106827364,1772422458377239]

def w6_7 := unpackStates codebook 32 [316943027145211911,311316028607310162,7018966699282620760,6990300622048264838,7001796709233787530,7015307975563567422,17388963943242293611,2689218941331506689,449605723563512328,433473539728220754,433548717812104259,288837530009482307,6]

def w6_8 := unpackStates codebook 32 [433487965449551879,2667824235916933157,4117704048583442873,144408916695187969,4468698933662909956,2667824235916938277,4261819236659298765,132013022721081857,288795349907538946,3748688146500105222,16573866779118535135,433473556907951105,432907766965470275,6991312107711135826,6990299132359893291,948942844944277822,7009959752026439249,361301816497426952,100925953]

def w6_9 := unpackStates codebook 32 [288794438562152455,288794447152158214,288794438562289158,288794438562354694,288794438562420230,433473667506050566,4622107206848939301,288794580336509441,288794438562485766,288794438527424006,433473667974501894,2824889480555136293,432909812133921793,144453854870717492,4972538197136442884,455433465941394948,433484679987140161,11967762963995362085,12111874862143046403,12616278020408280323,1015007570718688001,299563081187525891,288794447119980038,378045108819084038,449017456886273]

def w6_10 := unpackStates codebook 32 [577588855616503815,144427608392862787,144402176349177348,288794645399733764,5910456649554142470,1587625547118281799,1586960325348230059,1586960325348230060,3053731926545597229,73468283261945953,73468283278722562,144402175443208450,288794447153534472,144402173524055558,288794447120111112,288794447153600006,288794447153665542,649082417337800198,433473667536762134,433473667536762646,433473667536762902,288794447154119446,2667824231689207333,14205767213893354436,271945535269765379,72543737192120833,394242]

def w6_11 := unpackStates codebook 32 [433473669063442439,4049868579199725605,432909825018823681,144453854870716980,360775212895110660,73466880803079170,288794441842755076,432909635196691718,2667824235917068325,3901529058839953855,288794644727333125,288794432229410401,3748688160297002283,145595354165937457,603770439327888388,2667259082712534309,4045646454528999872,73537760127943985,603770439311111172,2667822032665956645,13917534630111937490,4769634179505784065,131333]

def w6_12 := unpackStates codebook 32 [432909635989733383,276730620024098145,361370048612401413,73466902277784065,288794448201320450,1311683295683349285,73469208675222017,649082418122523650,374933473680695077,433472732022768129,278982409653923380,73148468587397637,144400932871209986,288794442312517124,433473667517916422,2667824235916935973,6063259087607497701,16583670415667495425,127267397240488195,73549790364958981,288794442413181186,433473667518309638,2667824235917077285,2358478278623573]

def w6_13 := unpackStates codebook 32 [288794442461282311,3748688146493482246,144452897160302338,433561642464314921,17088070976387876961,283204534338191619,73504710354797057,17304246356656851202,284048959234704643,360786208021938437,144398613589000705,288794442564175364,6991279878197617926,73170458859602574,144402298670810114,603770439327626248,599269048656077394,128111822171275828,73172657843208705,144401027360490498,1540]

def w6_14 := unpackStates codebook 32 [288794442679386119,2668666457602204934,7001796724142506319,433473667519423752,2667824235917081893,9233793225276326911,128674772124041476,14566057782605513217,2668489457681957121,4193981559642293509,4829550048117654567,6991279879300055620,3748122993274336264,3325684050278023568,90920820964263425,73355241237579268,288794445434062338,144470338942807604,11615918551643152646,67240196]

def w6_15 := unpackStates codebook 32 [144401756967862279,3749248893130519556,144416677667406148,3748122993275515913,72562493364502812,3749530369728448514,338953072401319091,144401839360967681,3748122993276367878,145448019658146147,433473683528615428,342330784973146676,288798566838239745,3748688146549126150,145464512332562747,433473683780273668,603770439327665972,603770439327666228,15583303542349234484,288798687348654596,352480355334345027,1128119956341762]

def w6_16 := unpackStates codebook 32 [288903281646960647,4830394281154009441,649164047496905961,4830112807234263393,649176142191919574,355858063678566211,4828986920698840578,144636644484579801,358672826303333128,4829549870820034052,649102474845750524,9242240074532334177,649087349028160005,7014361169997731651,455435468700934406,433477521162916104]

def w6_17 := unpackStates codebook 32 [289782890949181447,16015653504573850374,6992122444509479937,9818698226940134205,433473531138147333,603770441311651937,403443818852778563,7371356867326071302,5911081174580659809,5909854788555900317,8814112258226913762,671689471659495945,5911351995733763410,5909854840095638953,12921400474213024232,1541]

def w6_18 := unpackStates codebook 32 [410955669399863303,11052121975419392516,5139178986676969729,651986223291650564,289851408579412050,289854707114296402,289858005649180498,5910976616834099026,5910976621128844747,5910976625423812044,5910417948962850254,6991245101982898180,427385692732065253,431889650781910881]

def w6_19 := unpackStates codebook 32 [18375814582980771847,6991422123306934533,6991426521353642246,472140216679859850,10475661421118393953,6991438615982268678,475236441625003669,11196237408742316385,9755081044044308742,6991448511587574018,7001515251806045855,183346873378079369,11105]

def w6_20 := unpackStates codebook 32 [11818573525529329671,6991459506704441606,12133100234030473534,6990305019426529542,7020937025383630506,481710348775260814,482836630156521825,7737473019475834209,13430018387216601185,6990036738659606790,6990311616566747400,15011069310889230996,1541]

def w6_21 := unpackStates codebook 32 [419118443724472327,138857349339304454,420332326050091528,420613809551331846,139420299293053446,139983249246605832,140546199134556678,432895672371139078,432793417781736786,432898970898003538,5839295501207468114,180532256063185161,6999263449006035809,6991416627155764728,6]

def w6_22 := unpackStates codebook 32 [7568582852175134727,5215566809412996449,5911081344566429793,5910418017682326012,5910976702733223392,5910977269668906471,5910977273963873778,2473048358309135933,5910518597209841962,433477559817601669,401175534929022787,4829552072376649220,289804065154794900,8737834316372525830,1540]

def w6_23 := unpackStates codebook 32 [288761444646977543,11836310860004016902,433477701551391749,305192567870696771,4829624793433661702,433548717812090298,289844747124693857,302940760276681478,449605733748400390,137714956727860803,4468710212301293060,15290853249113183028,145476606910267908,433473683948045828,15939371595454536500,145489801049801220,288837314375058948,2896947074589365300,394242]

def w6_24 := unpackStates codebook 32 [577589023116296199,15579083625264698164,1081447974682493441,158758503179564040,433477753091002153,603881889501286211,322925501285402194,324581365008581382,73327688982725121,144401628655911938,288794445063980548,433473667528664326,2667824235917117989,10170541947769390219,328240530611896580,73340883122258433,144401680195519490,288794445231752708,433473667529319686,603770439327633445,2667824235917120549,10314657135845246101,25837043969]

def w6_25 := unpackStates codebook 32 [288794445363740679,433473667529843974,2820667355900770085,73359574819930432,144398385955603458,433473668528801284,2896947074761427041,144470528521274370,433473667479053574,3053728636617179941,288794445567297633,2667259082934854918,6991382162889113874,2667926521905701133,7864698938555696296,2028036420006052353,433537723316568577,433473667536763926,433473667536764182,433473667536764950,433473667536765206]

def w6_26 := unpackStates codebook 32 [288794447154642951,288794670458869254,433473667643479558,5910447862067572758,144402176902827270,144402167239149060,144402176969934340,144402167255926276,144402177053820420,144402167272703492,144402406247368196,288794447117686278,433473667540260358,144470489386003041,144402208964085252,288794503010784772,144453854870715188,6991382162894357626,6992208992903127361,459653043622913030,6991279878192851990,8]

def w6_27 := unpackStates codebook 5 [288794447142162183,144398570068838150,433473669417993732,288794447120696071,433473667544192518]

def w7_0 := unpackStates codebook 32 [288794447141961223,730110222206577,11027070301899916547,433473667536715778,144402173495777800,361132406310700548,734508228018689,9153291381937079555,464156643249423104,144402173495712264,361132406344254980,736707251274241,11459415866127484163,433473667536715778,144402173495779336,361132498836981252,73468267877237249,288798836549883396,1586395172109819158,1519406330937671700,2840055748035843,504427364734797059,226594438720389379,608274507140038917,144402173495779592,361132406428141060,742204809413121,11819703836317123843,433473667536715778,144402173495780616,1540]

def w7_1 := unpackStates codebook 32 [144402173495781128,361132402032510468,747702367552001,12179991806506763523,433473667536715778,144402173495781896,361132499742950916,361132489683567105,1808202974636540417,7342564437197568,216204762541065475,73465055190319617,144402173849372162,144402173496268294,144399991653729393,73468430772143620,6991382160423126018,73468267501127688,216175720006026242,192819180976865541,578154008817238784,288794447141929646,73468267501389830,216175737185895426,193945080883708165,578154008817238784,288794447141929650,73468267501651974,216175758660731906,25837043973]

def w7_2 := unpackStates codebook 32 [144402173495784968,361132507208812036,288515150151288324,433472585122190854,1659017915158172950,6990714724988157962,288794438619109124,73468430766068230,433561660343845890,361132406780463201,766394065224193,13404970905151538435,433473667536715778,144402173495786248,361132406864348676,770792111735297,13693201281303250179,433473667536715778,144402173495787272,361132406931457540,454132762935809,14125546845530817795,433473667536715778,433473676044474887,1586960325415015446,727056479127143189,167200542819681024,288794438619109124,361174202398688006,100925953]

def w7_3 := unpackStates codebook 32 [288794447141935624,578819230582063880,288794447141929669,73468267502962694,216175840265110530,200700480324763909,578154008817238784,288794447141929674,73468267503224838,216174431515837442,144453863494254853,361132407132784132,788384297779713,14846122785910097155,433473667536715778,144402173495791368,144396749438912004,288794438855427588,144402173496268550,504428464246440708,361174202398671107,86703574352134657,202670815312217090,578154008817238784,288794447141929682,73468267503749126,216175896099685378,204359655022002437,578154008817238784,288794447141929687,73468267504076806,216175913279554562,25837043973]

def w7_4 := unpackStates codebook 32 [144402173495794184,361132407384442372,804876972196353,1443128819878790403,727056479126881557,374929075632145152,72909715935592961,433473668325442562,8144201382799672102,2667824235922076936,2668489457681957125,206329979858977104,578154008817238784,288794447141929695,73468267504666630,216175951934260226,108376687963668741,2739881829954946816,86700907110139139,216175956229227522,208581779672662277,578154008817238784,288794447141929704,73468267505256454,216174564659823618,210270629532926213,578154008817238784,288794447141931541,6478331117896485,226875445512045319,29397668228890885]

def w7_5 := unpackStates codebook 32 [288794447141934344,433473667503429128,6991279878192825110,216184258401165672,361132489676292357,210833581315195393,578154008817238784,288794447141929710,73468267505584134,216176012063802370,211959479393190149,578154008817238784,288794438619103649,433473667536725510,144402173495800328,361132402133173764,830165739635201,9513860827103429891,288794447141931521,433473667536715799,144402173496271624,288794438619109124,3748688146486080774,73468430766047745,212803914742236162,578154008817238784,288794447141929717,73468267506042886,2816420643996674,216198088094713091,746761935143436549,4406653551360]

def w7_6 := unpackStates codebook 32 [288794438619127048,433473667536725510,361132407854205041,835663297774081,17944599329540998403,433473667536715778,144402173496291592,288794447141934852,144402173768828934,73468267625645572,144399991653729282,288798837439858180,433473685152802310,608274038954984757,144402173495802376,361132407921313284,840061344285185,9657976015179285763,288794447141931521,433473667536715799,144402173496266760,288794438619109124,433472585172133382,3820745736300856102,288884611408396549,4901609695418544390,144467259530936872,361132407954867716,842260367540737,6614283257091]

def w7_7 := unpackStates codebook 32 [288794447141934600,291610279274551046,721005883886424582,6478331117896448,2163986235234780419,1658452766181490698,2739881829954946816,226875436905595693,73523268841178404,8144201384175469075,2477549502635471146,2739881829959152902,8216824134420727097,578154008817238784,288794447141929857,73468267515217926,216174586134660098,2823571697172741,90920824131093255,361190832552870914,73468328223703553,144402174253073410,288794447148164612,3820180587319853862,369071985797432626,144402492212642305,4]

def w7_8 := unpackStates codebook 32 [144402315279862280,3820180587325502724,80013677390008837,4901044499452789762,144478319038038371,91202299111359492,288876146026742165,288904733329086035,288882743096513363,7062860696559157843,291715846355682391,8145165664697739106,8152202878688260389,8146291998664847706,6975809]

def w7_9 := unpackStates codebook 32 [288794447141931528,3748808024929104200,803055191023812882,12035877086615961861,433473667536715777,144402173495838216,361132410286900740,996191995429377,1226956037765006595,464156643249423104,361136294950602865,217173436580233729,257011968341311749,10743062050398864643,1659017919386157827,433473667536716695,288794447142164759,144399991680079622,288794447144420868,144399991680145158,288794447144420868,288794438626645766,433473667536725510,288794438619213079,433473667536725510,433473667506439959,3820745740523867686,25837043973]

def w7_10 := unpackStates codebook 32 [433473667687972871,2739881829954956582,226875445512045407,3617804489945317770,144430975647220225,433473668747953668,7004511409727939637,144402388344898049,2032540088980801028,144504642926281217,433473669117052420,4266322836286687797,165227138574975489,433473670980306436,172618953351386692,4901609651399034372,311313815423943249,6292379718648091398,888060166934824452,311599415201826308,2405491756585059877,6]

def w7_11 := unpackStates codebook 32 [5981908408423874568,6991374848595485190,8146291732383363334,6991962977447080257,288794447729680683,144437400924456481,1952043284285497604,370990633587901699,144453863494254876,73468283077461508,361136398415561730,217198725347672577,1023749804901138693,361174202398671109,163264768017433089,361134242341979148,217200924370928129,121341029566775557,12184213931157423363,1659017919386157827,1693256513815310]

def w7_12 := unpackStates codebook 32 [288794447142846472,1659017963711787326,433473667536716208,433473667536731927,5910416255403230502,144402174235313668,291610279276840452,217207521440715270,228864470670246149,8173594644375011589,8365164045703471624,12688617089422918915,1659017919386157827,433473667536716210,288794447142040599,288794447148160774,361134272406909190,217215218022089217,267426542479606021,13120962653650486531,1659017919386157825,433473667536716215,73469062077155441,73469071253177346,73466859345019906,73469088433046530,394242]

def w7_13 := unpackStates codebook 32 [144402176767361032,144402168011949572,288794641172923908,3748688146486080774,360721341080666625,361356858801521153,374422355474383361,288794447981184002,274198434595095302,274761384548499717,3618684107871092997,144402388344897797,275605809483875844,276168759432052997,3616713783034118405,144402388344766725,360782913737917956,73527804393947649,73520228608640002,8143636229598217218,288794447156225542,433473667537249798,8144201382799684134,288794447156356616,288794447156422150,288794447156487686,6]

def w7_14 := unpackStates codebook 32 [288794756849532936,3820745740526040326,5983156375612686597,433484668005123132,16223661321932053557,6063540562584208643,6197292862191829253,2739881831062438914,2739881829955076548,2739881829955077095,608274038954984781,433473667536775206,3820745740524016934,433561649930502657,3820745740524008230,433561649925587457,433473667536776998,8144201382799680550,603772648551903599,433473667536635174,3820745740524015142,1795528811872769]

def w7_15 := unpackStates codebook 32 [288794447628664840,6991312872148120838,288794447158126086,433473667542885894,144402177692403825,288794448419489284,968562009144636422,433473667536780326,433473667536780838,433473667536635942,144401619531204721,288794445048251908,433473667528733958,3820745740523965493,329665497681494352,73348648423129601,288824362428400642,162980625798743046,288794445350241796,433473667529913606,91204506722510645,11400024647384040450,90130292500726020,144427647836226562,6]

def w7_16 := unpackStates codebook 32 [288794623269339144,144398390519030022,433473668580181508,90920824132617269,73366240616317954,288794503815758850,8144201382801192198,433473667530896648,3820745740523973429,12480888556610454700,337265322052681988,73376136213824001,144398635332142082,288794433337755140,433473667531289862,3820745740523974965,12841176526800093645,99700441708888324,339798607261991938,73386031818473985,144401856557614082,433473669117052420,288794445920667761,433473667532010758]

def w7_17 := unpackStates codebook 32 [144401872931979272,288794446004553220,5982471435657557254,5983156742513886210,144401890917352518,288794446054884868,433473667532666118,3820745740523980853,288884602788970811,449623326202884358,73404723516159059,144401929572058114,288794446222657028,433473667533255942,8144201382799461941,433473683810497800,15151241660664697156,145475576118116868,433473683982648836,15871817601043978820,145485471722766852,433473684083312132]

def w7_18 := unpackStates codebook 32 [145488482477998088,4901609651751355908,353044413422896355,288798717430334466,167200544067437574,288798721725329668,4901609651102368774,15151244327906443851,145498665862300161,433473684284638724,15295356848740559940,144631151187984897,433473671047415300,15511529630854344004,145503063908811265,8144201384229864964,4901609651158795272,356985063096845555,288798777559876610,4901609651106825222,133493931588584694,288798786149811202,6]

def w7_19 := unpackStates codebook 32 [145513771245436936,433473684519519748,4902292465043793220,359799812863952125,288798820509549570,7741975848711046150,4902274881487505521,442764892995584535,433473671131301473,15943875195081950020,288882678705684993,288799396035326214,4901609651107218438,398924834626733447,288795388830680066,289789493371236614,10255547390795535110,433477581560742917,402319027021910867,1540]

def w7_20 := unpackStates codebook 32 [402511420098543624,5982473577085208068,455510431784764828,135762225637229666,5982473577219425796,5982593418629763686,433605961136211361,16452503145239827027,433477671755056129,136888123983521107,5982473577320089092,288766194897651111,6292379718711268102,289826124147525124,137451073940771590,5982473577454306820,289831621664966063,6614345143046]

def w7_21 := unpackStates codebook 32 [410392719446441992,608274040084432388,411607701253371219,315821573172037124,5982473618872230150,6990726022060966982,433477774834299140,433485014857167955,5982473577806628977,289859109455660486,5983156375619326726,288769493432534474,14795175815124046598,433473578651223045,17105241417134244946,17177298550835512833,1537]

def w7_22 := unpackStates codebook 32 [17222893078373924872,8962732830629168641,141408216250933766,8167384602667147782,6991281911339839781,608274182299873545,432906736165322082,434000750234959714,434001849746620514,425135003228578146,425697942737936902,426260892748440070,455815765303190022,17393471333435836529,1541]

def w7_23 := unpackStates codebook 32 [9440672922277707784,17609644115599951362,442023492374889989,17969932071059196017,18114047273982887429,18258162462092297733,7064020287630738949,7063340222637278849,6991282645779220099,8144351393214918918,474691083791566480,476942866240858225,3058232916712005745,728852849]

def w7_24 := unpackStates codebook 32 [433473667536715784,968676827519321766,12497777774335273329,481446736065163526,6589055093289955441,483698283599981169,8162899030880729201,485668608554370745,185334815745556081,186460690493570417,7073573265670838129,2153]

def w7_25 := unpackStates codebook 32 [3099604646940049415,8160818716181872225,594864856298451272,7091868726997441377,8143232090408814664,8143236488358097277,2689500416308216471,5982536577545472006,305192578021066274,5062897020550071302,883838041997903364,2897019652557658628,394242]

def w7_26 := unpackStates codebook 15 [291610597102125064,3748688202338350342,2451097583494631170,2667824235922072838,90957125244813632,288794503547323394,433547339045283334,1603569960403272787,798832598188098873,374387033629655301,938545350816563713]

def w8_0 := unpackStates codebook 32 [288794447141938695,73468267859543665,7045697908376578,311317938525242627,144402173497313286,2091928641201178116,3748688146486067968,216194806807003649,73505676688752901,361132485448696834,73468362046571009,361132545578238978,216275071155831297,20556495229944069,1155179918703789315,578154008817238784,433473667536715806,288794447141931527,73468297521661553,433473668325442562,433473667536729367,433473667536719383,433473667536727319,433473667536740119,433473667539796759,2739881829955084070,2604776048763667789,387632850209472773,100925953]

def w8_1 := unpackStates codebook 28 [288794545959927816,3820745740530103558,92945042267832675,288794679909417986,4901609652334179590,288904668938240598,5855812029772940294,433561633819067394,433547687019960147,433585070415285331,7063369770470802515,457786090617701971,4715565065585100385,603773107684076145]

def w9_0 := unpackStates codebook 1 [433473667536715783]

def stateIndex : Nat → StateIndex
  | 4 => .block w4_0
  | 5 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859129744896 18374966858559310848)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18446462603027742720 18446462603027742720)] (.block w5_0) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757382013288497344 14757382013288497344)] (.block w5_1) (.block w5_2))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18422817605466914560 18422817605466914560), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744073703980800 18446744069414584320)] (.block w5_3) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 17216961135462248174 14757395258967641292)] (.block w5_4) (.block w5_5)))
  | 6 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401280 17361641481138401280)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446650250148948650 0)] (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292)] (.branch [(combineWords 4919131752989213764 14757395258967641292)] (.block w6_0) (.branch [(combineWords 12297641735351828480 12297641735351828480), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757394382794312704 14757394382794312704)] (.block w6_1) (.block w6_2))) (.branch [(combineWords 12297829382473034410 11574427651397386240)] (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277895850 18446744069414584320)] (.block w6_3) (.block w6_4)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757170082422194176 14757170082422194176)] (.block w6_5) (.block w6_6)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757382013288497344 14757382013288497344), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18446462603027742720 18446462603027742720)] (.block w6_7) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 17361641481138401520)] (.block w6_8) (.block w6_9))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17216961131453612032 17216961131453612032), (combineWords 17361641481138401520 17361641481138401520)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 16204198715729174752 13889313184910721216)] (.block w6_10) (.block w6_11)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361623820232876256 17361623820232876256)] (.block w6_12) (.block w6_13))))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414606165 18446744069414606165)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462602943528960 18446462602943528960)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18085043208171727530 17361641477096079360)] (.block w6_14) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18422818335611355050 0)] (.block w6_15) (.block w6_16))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709529770 18446744069414584320)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446738554676574970 0)] (.block w6_17) (.block w6_18)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14699749187159851008)] (.block w6_19) (.block w6_20)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18422817605466914560 18422817605466914560), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744072277895850 18446744069414584320), (combineWords 18446744073709551615 12297829382473034410)] (.block w6_21) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446673709260324864 18446673709260324864)] (.block w6_22) (.block w6_23))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14974415777481871311 14757395258967641292)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18082217421685453040 18082217421685453040)] (.block w6_24) (.block w6_25)) (.branch [(combineWords 12297829747545254655 12297829747545254655)] (.block w6_26) (.block w6_27)))))
  | 7 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 14974415777481871311 14974415777481871311)] (.branch [(combineWords 11574427654092267680 11574427654092267680), (combineWords 12297829382473034410 12297829382473034410)] (.branch [(combineWords 71777214294589695 71777214294589695), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.branch [(combineWords 2863311530 2863311530)] (.block w7_0) (.branch [(combineWords 281470681808895 0)] (.block w7_1) (.block w7_2))) (.branch [(combineWords 3689292520605548544 3689292520605548544)] (.block w7_3) (.branch [(combineWords 6148914691236517205 6148914691236517205), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446744069414584320)] (.block w7_4) (.block w7_5)))) (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 18446462603027742720)] (.branch [(combineWords 12297828652328593920 12297828652328593920)] (.block w7_6) (.branch [(combineWords 12297829382473034410 0), (combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641477096079360 17361641477096079360)] (.block w7_7) (.block w7_8))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757395258967641292 14757395258967641292), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073456906480 18446744073456906480)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 13889313184910721216 13889313184910721216), (combineWords 14757170082422194176 14757170082422194176), (combineWords 18374966859414961920 18374966859414961920)] (.block w7_9) (.block w7_10)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757170082422194176 14757170082422194176), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 14757170082422194176)] (.block w7_11) (.block w7_12))))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446612720724707464 18446612720724707464)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18085043205308416000 18085043205308416000), (combineWords 18374966859414961920 18374966859414961920)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17294086455919964160 17294086455919964160)] (.block w7_13) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481122672640 17361641481122672640)] (.block w7_14) (.block w7_15))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18422724877122972330 18422724877122972330)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374950366740541440 18374950366740541440)] (.block w7_16) (.block w7_17)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18442521884633399280 17361641481138401520)] (.block w7_18) (.block w7_19)))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073692774400 18446744073692774400)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446727516610621680 18446462603027742720)] (.block w7_20) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744070273577779 18446744070273577779)] (.block w7_21) (.block w7_22))) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 13889313184910721216)] (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18374966859414961920 18374966859414961920), (combineWords 18446462603027742720 18446462603027742720), (combineWords 18446744069414584320 18446744069414584320), (combineWords 18446744073709551615 0), (combineWords 18446744073709551615 14699973487531969536)] (.block w7_23) (.block w7_24)) (.branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520), (combineWords 18422818335611355050 18422818335611355050)] (.block w7_25) (.block w7_26)))))
  | 8 => .branch [(combineWords 12297829382473034410 12297829382473034410), (combineWords 14757395258967641292 14757395258967641292), (combineWords 17361641481138401520 17361641481138401520)] (.block w8_0) (.block w8_1)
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
private lemma c5_5 : w5_5.all (blocked 5) = true := by decide +kernel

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
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5]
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
    ((combineWords 16927599439083399680 16927599438510735360) : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      ((combineWords 16927599439083399680 16927599438510735360) : Nat).testBit (tableIndex x)) :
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
      ((combineWords 16927599439083399680 16927599438510735360) : Nat).testBit (tableIndex x)) : False := by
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
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 2]⟩,
    ⟨.and, [1, 4]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [0, 13]⟩,
    ⟨.or, [10, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩

lemma witness_legal : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    ((combineWords 16927599439083399680 16927599438510735360) : Nat).testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.L_meta_115360_aux

theorem PEqualNP.Outside.L_meta_115360 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit ((312 * 1000000000000000000 + 259094635040833153) * 1000000000000000000 + 660015880228618240) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit ((312 * 1000000000000000000 + 259094635040833153) * 1000000000000000000 + 660015880228618240) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  by_cases hs : 10 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_115360_aux.witness, PEqualNP.Outside.L_meta_115360_aux.witness_legal, Nat.le_trans (by decide) hs,
      PEqualNP.Outside.L_meta_115360_aux.witness_eval⟩
  · obtain ⟨C, hfan, hsize, hrep⟩ := h
    exact False.elim (PEqualNP.Outside.L_meta_115360_aux.rulesOut C hfan (by omega) hrep)
