import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115219_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 18 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 18) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 18)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 18)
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

def roots : List Nat := [29023, 110228, 150548, 168166, 221432, 231168, 260096]
def target : Nat := 7616
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (17, 8), (4, 11), (14, 12), (9, 10), (5, 7), (1, 6), (2, 10),
  (0, 8), (15, 7), (3, 6), (13, 11), (9, 8), (1, 12), (13, 8),
  (5, 6), (15, 10), (16, 10), (14, 11), (3, 8), (16, 7), (2, 12),
  (13, 12), (2, 7), (1, 8), (17, 11), (13, 7), (15, 12), (15, 11),
  (2, 11), (16, 11), (4, 6), (9, 7), (14, 6), (4, 7), (4, 10),
  (17, 7), (17, 10), (17, 6), (17, 12), (0, 12), (2, 6), (14, 8),
  (0, 11), (5, 12), (3, 12), (9, 11), (13, 6), (16, 8), (1, 7),
  (9, 6)
]

def data_3_0 : List (List Nat) := [
  [95, 110228, 150772],
  [191, 110228, 150548],
  [255, 110228, 150612],
  [255, 110292, 150548],
  [37062, 163072, 221432],
  [110228, 111531, 261888],
  [110228, 111595, 261952],
  [110228, 150548, 261952],
  [110228, 150612, 261888],
  [110228, 150772, 262048],
  [110292, 111595, 261888],
  [110292, 150548, 261888]]

def data_3_1 : List (List Nat) := [
  [150548, 151851, 261888],
  [150548, 151915, 261952],
  [150612, 151915, 261888],
  [163072, 168134, 221432],
  [163072, 168166, 221400]]

def data_4_0 : List (List Nat) := [
  [64, 255, 110228, 150548],
  [64, 110228, 111595, 261888],
  [64, 110228, 150548, 261888],
  [64, 110228, 150548, 261952],
  [64, 110228, 150612, 261888],
  [64, 110292, 150548, 261888],
  [64, 150548, 151915, 261888],
  [68, 110228, 150548, 261888],
  [95, 110228, 131296, 150548],
  [192, 110228, 150548, 261888],
  [255, 29023, 110228, 150772],
  [255, 110228, 154710, 221432]]

def data_4_1 : List (List Nat) := [
  [320, 110228, 150548, 261888],
  [351, 110228, 150772, 231168],
  [351, 131296, 150548, 241556],
  [1983, 110228, 150548, 231168],
  [2047, 110228, 150548, 231232],
  [2047, 110228, 150612, 231168],
  [2047, 110292, 150548, 231168],
  [3220, 29023, 168166, 231168, 260320],
  [3220, 29023, 168166, 231392, 260096],
  [4160, 110228, 150548, 261888],
  [4166, 107136, 221432, 261888],
  [4166, 110228, 150548, 261952]]

def data_4_2 : List (List Nat) := [
  [4166, 110228, 150612, 261888],
  [4166, 110292, 150548, 261888],
  [4166, 155007, 221432, 261888],
  [4422, 110228, 131296, 150548, 261888],
  [7254, 110228, 221432, 261888],
  [8272, 110228, 150548, 261888],
  [8276, 110228, 150548, 261888],
  [12372, 110228, 150548, 231168],
  [16464, 110228, 150548, 261888],
  [16468, 110228, 150548, 261888],
  [16468, 110228, 150772, 261888],
  [16724, 110228, 150772, 260096]]

def data_4_3 : List (List Nat) := [
  [24640, 110228, 150548, 261888],
  [24664, 110228, 150548, 261952],
  [24664, 110228, 150612, 261888],
  [24664, 110292, 150548, 261888],
  [24664, 168166, 231168, 260736],
  [28736, 110228, 150548, 261888],
  [28756, 110228, 150548, 231168],
  [28767, 110228, 150772, 260096],
  [28928, 29023, 110228, 150772],
  [28928, 37062, 150548, 221432],
  [28928, 90328, 150548, 168166],
  [28992, 110228, 150548, 261888]]

def data_4_4 : List (List Nat) := [
  [29023, 35988, 168160, 231168],
  [29023, 40704, 110228, 131296, 150548],
  [29023, 99072, 110228, 168160],
  [29023, 107136, 168160, 231168],
  [29023, 110228, 111360, 131296],
  [29023, 110228, 111371, 261888],
  [29023, 110228, 131296, 150548, 237312],
  [29023, 110228, 131296, 150783],
  [29023, 110228, 150548, 160224],
  [29023, 110228, 150548, 235328],
  [29023, 110228, 150548, 259904],
  [29023, 110228, 150548, 261952]]

def data_4_5 : List (List Nat) := [
  [29023, 110228, 150612, 261888],
  [29023, 110228, 150752, 261888],
  [29023, 110228, 150772, 259840],
  [29023, 110228, 150772, 260352],
  [29023, 110228, 150772, 261888],
  [29023, 110228, 150772, 261908],
  [29023, 110228, 150772, 262036],
  [29023, 110228, 151028, 260096],
  [29023, 110228, 163071, 168160],
  [29023, 110292, 150548, 261888],
  [29023, 110484, 150772, 260096],
  [29023, 110495, 150548, 231168]]

def data_4_6 : List (List Nat) := [
  [29023, 111488, 168166, 221432],
  [29023, 126879, 150548, 231168],
  [29023, 131296, 150548, 235396],
  [29023, 135264, 150548, 231168],
  [29023, 150548, 151648, 231168],
  [29023, 150548, 159968, 241556],
  [29023, 150548, 168032, 231168],
  [29023, 150548, 168128, 231168],
  [29023, 150548, 168132, 231168],
  [29023, 150655, 168166, 221432],
  [29023, 150772, 151915, 261888],
  [29023, 155007, 168160, 231168]]

def data_4_7 : List (List Nat) := [
  [29023, 168160, 183444, 231168],
  [29023, 224404, 231168, 260320],
  [29023, 224404, 231392, 260096],
  [29023, 231168, 257172, 260320],
  [30911, 110228, 150548, 260096],
  [30975, 110228, 150548, 260160],
  [30975, 110228, 150612, 260096],
  [30975, 110292, 150548, 260096],
  [32964, 110228, 150548, 261888],
  [37062, 163167, 221432, 261888],
  [40711, 110228, 154710, 261888],
  [61919, 150548, 168160, 231168]]

def data_4_8 : List (List Nat) := [
  [73936, 110228, 150548, 261888],
  [97759, 168166, 221432, 261888],
  [107433, 110228, 221432, 261888],
  [110228, 110292, 150548, 261888],
  [110228, 111531, 231168, 260096],
  [110228, 111595, 231168, 260160],
  [110228, 111595, 231232, 260096],
  [110228, 131136, 150548, 261888],
  [110228, 131140, 150548, 261888],
  [110228, 131296, 150548, 261952],
  [110228, 131296, 150548, 262048],
  [110228, 131296, 150612, 261888]]

def data_4_9 : List (List Nat) := [
  [110228, 146518, 221432, 261888],
  [110228, 147536, 150548, 261888],
  [110228, 147536, 154710, 261888],
  [110228, 150548, 150612, 261888],
  [110228, 150548, 161856, 231168],
  [110228, 150548, 163904, 261888],
  [110228, 150548, 168000, 261888],
  [110228, 150548, 168166, 261952],
  [110228, 150548, 196672, 261888],
  [110228, 150548, 221248, 261888],
  [110228, 150548, 221432, 261952],
  [110228, 150548, 231168, 260160]]

def data_4_10 : List (List Nat) := [
  [110228, 150548, 231168, 260416],
  [110228, 150548, 231168, 261952],
  [110228, 150548, 231232, 260096],
  [110228, 150548, 231232, 260160],
  [110228, 150548, 231232, 261888],
  [110228, 150548, 231232, 261952],
  [110228, 150548, 235328, 260096],
  [110228, 150548, 235488, 259935],
  [110228, 150548, 235494, 259928],
  [110228, 150548, 255808, 260096],
  [110228, 150548, 259904, 260096],
  [110228, 150548, 259904, 260320]]

def data_4_11 : List (List Nat) := [
  [110228, 150548, 259935, 262112],
  [110228, 150548, 260096, 261952],
  [110228, 150548, 260160, 261888],
  [110228, 150548, 260160, 261952],
  [110228, 150548, 261888, 261952],
  [110228, 150548, 261888, 262079],
  [110228, 150548, 261952],
  [110228, 150548, 261958, 262136],
  [110228, 150548, 261976, 262118],
  [110228, 150548, 261983, 262112],
  [110228, 150612, 168166, 261888],
  [110228, 150612, 221432, 261888]]

def data_4_12 : List (List Nat) := [
  [110228, 150612, 231168, 260096],
  [110228, 150612, 231168, 261888],
  [110228, 150612, 231232, 260096],
  [110228, 150612, 260096, 261888],
  [110228, 150612, 261888],
  [110228, 150772, 163167, 261888],
  [110228, 150772, 231168, 261792],
  [110228, 150772, 233120, 261888],
  [110228, 150772, 233376, 260096],
  [110228, 150772, 259935, 261888],
  [110228, 150772, 260447, 261888],
  [110228, 150772, 261888, 261983]]

def data_4_13 : List (List Nat) := [
  [110228, 150868, 231168, 260096],
  [110228, 154710, 221432, 261888],
  [110228, 154710, 224508, 261888],
  [110228, 154710, 255992, 261888],
  [110228, 154710, 257788, 261888],
  [110228, 154966, 221432, 261888],
  [110228, 158812, 187638, 261888],
  [110228, 161119, 168160, 231168],
  [110228, 162902, 221432, 261888],
  [110228, 163158, 221432, 261888],
  [110228, 163167, 221408, 261888],
  [110228, 183380, 231168, 260096]]

def data_4_14 : List (List Nat) := [
  [110228, 216148, 231168, 260096],
  [110292, 111595, 231168, 260096],
  [110292, 131296, 150548, 261888],
  [110292, 150548, 168166, 261888],
  [110292, 150548, 221432, 261888],
  [110292, 150548, 231168, 260096],
  [110292, 150548, 231168, 261888],
  [110292, 150548, 260096, 261888],
  [110292, 150548, 261888],
  [110303, 150548, 168166, 221432],
  [111298, 221432, 231168, 260096],
  [111302, 221432, 231168, 260096]]

def data_4_15 : List (List Nat) := [
  [114390, 150548, 255992, 261888],
  [114390, 150548, 257788, 261888],
  [123608, 168166, 231168, 260096],
  [126684, 150548, 245494, 261888],
  [126877, 163167, 221432, 261888],
  [131039, 150548, 241396, 261888],
  [131039, 163072, 168166, 221432],
  [131296, 150548, 241556, 261792],
  [135266, 163167, 221432, 261888],
  [150548, 151851, 231168, 260096],
  [150548, 151915, 231168, 260160],
  [150548, 151915, 231232, 260096]]

def data_4_16 : List (List Nat) := [
  [150548, 231168, 241364, 260096],
  [150612, 151915, 231168, 260096],
  [150845, 221432, 231168, 260096],
  [150879, 168166, 221432, 241556],
  [151915, 154710, 221432, 261888],
  [154710, 221432, 257684, 261888],
  [154710, 221432, 261780, 261888],
  [163072, 168166, 221432, 262111],
  [163167, 168134, 221432, 261888],
  [163167, 168166, 221400, 261888],
  [163167, 168166, 221432, 262032],
  [163167, 168166, 225528, 241556]]

def data_4_17 : List (List Nat) := [
  [168166, 221432, 228831, 261888]]

def data_5_0 : List (List Nat) := [
  [64, 2047, 110228, 150548, 231168],
  [64, 4166, 110228, 150548, 261888],
  [64, 24664, 110228, 150548, 261888],
  [64, 29023, 110228, 150548, 261888],
  [64, 30975, 110228, 150548, 260096],
  [64, 110228, 111595, 231168, 260096],
  [64, 110228, 131296, 150548, 261888],
  [64, 110228, 150548, 168166, 261888],
  [64, 110228, 150548, 221432, 261888],
  [64, 110228, 150548, 231168, 260096],
  [64, 110228, 150548, 231168, 260160],
  [64, 110228, 150548, 231168, 261888]]

def data_5_1 : List (List Nat) := [
  [64, 110228, 150548, 231232, 260096],
  [64, 110228, 150548, 260096, 261888],
  [64, 110228, 150548, 261888],
  [64, 110228, 150612, 231168, 260096],
  [64, 110292, 150548, 231168, 260096],
  [64, 150548, 151915, 231168, 260096],
  [68, 110228, 150548, 231168, 260096],
  [95, 110228, 150548, 168166, 221432],
  [107, 29023, 150548, 168166, 221432],
  [192, 110228, 150548, 231168, 260096],
  [255, 4166, 110228, 150548, 221432],
  [255, 24664, 110228, 150548, 168166]]

def data_5_2 : List (List Nat) := [
  [255, 29023, 110228, 131296, 150548],
  [255, 110228, 163167, 168166, 221432],
  [256, 29023, 110228, 150772, 260096],
  [320, 110228, 150548, 231168, 260096],
  [351, 110228, 131296, 150548, 231168],
  [351, 150548, 168166, 221432, 241556],
  [363, 24664, 150548, 168166, 231168],
  [1003, 29023, 168166, 221432, 241556],
  [1375, 110228, 168166, 221432, 231168],
  [1823, 29023, 110228, 150548, 231168],
  [2047, 29023, 110228, 150772, 231168],
  [2047, 29023, 131296, 150548, 241556]]

def data_5_3 : List (List Nat) := [
  [2047, 110228, 154710, 221432, 231168],
  [2047, 114390, 150548, 221432, 231168],
  [2047, 163167, 168166, 221432, 241556],
  [3092, 4166, 110228, 221432, 261888],
  [3092, 24664, 168166, 231168, 261780],
  [3092, 28760, 110228, 168166, 231168],
  [3092, 29023, 37062, 221432, 231168, 260096],
  [3092, 29023, 90328, 168166, 231168, 260096],
  [3092, 29023, 110228, 168160, 231168],
  [3092, 114390, 221432, 231168, 260096],
  [3092, 126684, 168166, 231168, 260096],
  [3220, 29023, 131296, 168166, 231168, 260096]]

def data_5_4 : List (List Nat) := [
  [3220, 29023, 168166, 221432, 231168, 260096],
  [4160, 29023, 110228, 150548, 231168],
  [4160, 110228, 150548, 231168, 260096],
  [4166, 24664, 110228, 150548, 261888],
  [4166, 28760, 110228, 150548, 231168],
  [4166, 40711, 110228, 150548, 261888],
  [4166, 107136, 221432, 231168, 260096],
  [4166, 110228, 111595, 221432, 261888],
  [4166, 110228, 131296, 150548, 261888],
  [4166, 110228, 150548, 221432, 259840],
  [4166, 110228, 150548, 221432, 260352],
  [4166, 110228, 150548, 221432, 261888]]

def data_5_5 : List (List Nat) := [
  [4166, 110228, 150548, 221432, 261908],
  [4166, 110228, 150548, 224508, 261888],
  [4166, 110228, 150548, 231168, 260160],
  [4166, 110228, 150548, 231232, 260096],
  [4166, 110228, 150548, 255992, 261888],
  [4166, 110228, 150548, 257788, 261888],
  [4166, 110228, 150548, 260344, 261888],
  [4166, 110228, 150548, 261888, 262136],
  [4166, 110228, 150612, 231168, 260096],
  [4166, 110228, 150804, 221432, 260096],
  [4166, 110228, 154710, 221432, 261888],
  [4166, 110228, 162836, 221432, 231168]]

def data_5_6 : List (List Nat) := [
  [4166, 110228, 163167, 221432, 261888],
  [4166, 110292, 150548, 231168, 260096],
  [4166, 114390, 150548, 221432, 261888],
  [4166, 150548, 151915, 221432, 261888],
  [4166, 150548, 221432, 257684, 261888],
  [4166, 150548, 221432, 261780, 261888],
  [4166, 155007, 221432, 231168, 260096],
  [4166, 163167, 221432, 241556, 260096],
  [4422, 110228, 131296, 150548, 231168, 260096],
  [4422, 110228, 150548, 168166, 221432, 261888],
  [4422, 110228, 150548, 221432, 261888],
  [4422, 110228, 168166, 221432, 261140]]

def data_5_7 : List (List Nat) := [
  [4422, 150548, 168166, 221432, 261780],
  [4422, 150548, 221432, 241556, 260096],
  [7254, 110228, 221432, 231168, 260096],
  [8272, 110228, 150548, 231168, 260096],
  [8276, 110228, 150548, 231168, 260096],
  [12374, 110228, 150548, 221432, 261888],
  [12374, 110228, 150548, 231168, 260344],
  [12374, 110228, 224508, 231168, 260096],
  [12374, 150548, 221432, 231168, 261780],
  [12630, 150548, 221432, 241556, 260096],
  [16464, 110228, 150548, 231168, 260096],
  [16468, 110228, 150548, 231168, 260096]]

def data_5_8 : List (List Nat) := [
  [16468, 110228, 150772, 231168, 260096],
  [20566, 110228, 150548, 221432, 261888],
  [20587, 29023, 131296, 150548, 260096],
  [20587, 29023, 168166, 221432, 261140],
  [20587, 163167, 168166, 221432, 260096],
  [24640, 110228, 150548, 231168, 260096],
  [24664, 30975, 150548, 168166, 261780],
  [24664, 93977, 110228, 150548, 261888],
  [24664, 93977, 150548, 231168, 261780],
  [24664, 107136, 168166, 231168, 260096],
  [24664, 110228, 111595, 168166, 261888],
  [24664, 110228, 131296, 150548, 261888]]

def data_5_9 : List (List Nat) := [
  [24664, 110228, 150548, 168166, 235264],
  [24664, 110228, 150548, 168166, 259840],
  [24664, 110228, 150548, 168166, 260352],
  [24664, 110228, 150548, 168166, 261888],
  [24664, 110228, 150548, 168166, 261908],
  [24664, 110228, 150548, 168166, 261976],
  [24664, 110228, 150548, 187638, 261888],
  [24664, 110228, 150548, 231168, 260160],
  [24664, 110228, 150548, 231232, 260096],
  [24664, 110228, 150548, 235494, 261888],
  [24664, 110228, 150548, 245494, 261888],
  [24664, 110228, 150548, 260326, 261888]]

def data_5_10 : List (List Nat) := [
  [24664, 110228, 150548, 261888, 262118],
  [24664, 110228, 150612, 231168, 260096],
  [24664, 110228, 150804, 168166, 260096],
  [24664, 110228, 154710, 231168, 260096],
  [24664, 110228, 158812, 168166, 261888],
  [24664, 110228, 162836, 168166, 231168],
  [24664, 110228, 168166, 187412, 231168],
  [24664, 110228, 187638, 255992, 260096],
  [24664, 110292, 150548, 231168, 260096],
  [24664, 111595, 168166, 231168, 261780],
  [24664, 126684, 150548, 168166, 261888],
  [24664, 130708, 150548, 168166, 231168]]

def data_5_11 : List (List Nat) := [
  [24664, 150548, 151915, 168166, 261888],
  [24664, 150548, 168166, 231168, 245396],
  [24664, 150548, 168166, 231168, 261780],
  [24664, 150548, 168166, 231168, 261852],
  [24664, 150548, 168166, 249620, 261780],
  [24664, 150548, 168166, 255832, 261780],
  [24664, 150548, 168166, 257684, 261888],
  [24664, 155007, 168166, 231168, 260096],
  [24664, 158812, 168166, 231168, 261780],
  [24664, 163167, 168166, 241556, 260096],
  [24668, 110228, 150548, 168166, 261888],
  [24668, 110228, 187638, 231168, 260096]]

def data_5_12 : List (List Nat) := [
  [24668, 150548, 168166, 231168, 261780],
  [24920, 110228, 150548, 168166, 261888],
  [24920, 110228, 168166, 221432, 261140],
  [24920, 150548, 168166, 231168, 261780],
  [24920, 150548, 168166, 241556, 260096],
  [24924, 150548, 168166, 241556, 260096],
  [28672, 29023, 110228, 150772, 231168],
  [28672, 29023, 131296, 150548, 241556],
  [28672, 163167, 168166, 221432, 241556],
  [28736, 29023, 110228, 150548, 231168],
  [28736, 110228, 150548, 231168, 260096],
  [28736, 110228, 150548, 231168, 260320]]

def data_5_13 : List (List Nat) := [
  [28742, 110228, 150548, 221432, 261888],
  [28742, 150548, 221432, 231168, 261780],
  [28758, 150548, 221432, 231168, 261780],
  [28760, 30975, 110228, 150548, 168166],
  [28760, 93977, 110228, 150548, 231168],
  [28760, 110228, 111595, 168166, 231168],
  [28760, 110228, 150548, 168166, 231168],
  [28760, 110228, 150548, 168166, 249620],
  [28760, 110228, 150548, 168166, 259928],
  [28760, 110228, 150548, 168166, 261888],
  [28760, 110228, 150548, 231168, 235494],
  [28760, 110228, 162908, 168166, 231168]]

def data_5_14 : List (List Nat) := [
  [28760, 110228, 163167, 168166, 231168],
  [28760, 130780, 150548, 168166, 231168],
  [28760, 150548, 151915, 168166, 231168],
  [28760, 150548, 168166, 231168, 257684],
  [28760, 150548, 168166, 231168, 261780],
  [28764, 110228, 150548, 168166, 231168],
  [28764, 150548, 168166, 231168, 261780],
  [28767, 110228, 131296, 150548, 260096],
  [28767, 110228, 168166, 221432, 261140],
  [28767, 150548, 168166, 221432, 261780],
  [28928, 29023, 110228, 131296, 150548],
  [28928, 131039, 150548, 168166, 221432]]

def data_5_15 : List (List Nat) := [
  [28998, 110228, 150548, 221432, 261888],
  [29016, 110228, 150548, 168166, 221432],
  [29016, 110228, 150548, 168166, 231168],
  [29016, 110228, 150548, 168166, 261888],
  [29023, 30975, 110228, 150548, 168160],
  [29023, 30975, 110228, 150548, 260320],
  [29023, 30975, 110228, 150772, 260096],
  [29023, 32896, 150548, 168160, 231168],
  [29023, 32900, 150548, 168160, 231168],
  [29023, 35988, 168166, 221432, 261888],
  [29023, 35988, 168166, 231168, 260344],
  [29023, 37062, 150548, 221432, 261888]]

def data_5_16 : List (List Nat) := [
  [29023, 37062, 150548, 231168, 260344],
  [29023, 38912, 110228, 131296, 150548, 231168],
  [29023, 40704, 110228, 150548, 168166, 221432],
  [29023, 40711, 110228, 131296, 150548, 261888],
  [29023, 40711, 150548, 168166, 262036],
  [29023, 40711, 168166, 241556, 261140],
  [29023, 73872, 131296, 150548, 261888],
  [29023, 73872, 150548, 168160, 231168],
  [29023, 73872, 150548, 231168, 260320],
  [29023, 73872, 150548, 231392, 260096],
  [29023, 73936, 150548, 231168, 260096],
  [29023, 76948, 168166, 221432, 261888]]

def data_5_17 : List (List Nat) := [
  [29023, 76948, 168166, 231168, 260344],
  [29023, 90328, 150548, 168166, 261888],
  [29023, 93977, 150548, 221432, 262036],
  [29023, 93977, 221432, 241556, 261140],
  [29023, 93983, 110228, 150548, 231168],
  [29023, 99072, 110228, 168166, 260344],
  [29023, 107136, 168166, 221432, 261888],
  [29023, 107136, 168166, 231168, 260344],
  [29023, 107392, 168166, 221432, 260096],
  [29023, 108672, 150548, 231168, 260320],
  [29023, 108688, 150548, 168160, 231168],
  [29023, 109716, 168166, 231168, 260344]]

def data_5_18 : List (List Nat) := [
  [29023, 110228, 111360, 168166, 221432],
  [29023, 110228, 111371, 231168, 260096],
  [29023, 110228, 111595, 131296, 261888],
  [29023, 110228, 111595, 168160, 231168],
  [29023, 110228, 111595, 231168, 260320],
  [29023, 110228, 130847, 150548, 261888],
  [29023, 110228, 131296, 150528, 261888],
  [29023, 110228, 131296, 150548, 235264],
  [29023, 110228, 131296, 150548, 235264, 260096],
  [29023, 110228, 131296, 150548, 235494, 261888],
  [29023, 110228, 131296, 150548, 259840],
  [29023, 110228, 131296, 150548, 260352]]

def data_5_19 : List (List Nat) := [
  [29023, 110228, 131296, 150548, 261888],
  [29023, 110228, 131296, 150548, 261908],
  [29023, 110228, 131296, 150548, 262036],
  [29023, 110228, 131296, 150548, 262112],
  [29023, 110228, 131296, 150772, 261888],
  [29023, 110228, 131296, 150804, 260096],
  [29023, 110228, 131300, 150548, 261888],
  [29023, 110228, 131552, 150548, 260096],
  [29023, 110228, 132096, 168160, 231168],
  [29023, 110228, 135392, 150548, 231168],
  [29023, 110228, 135392, 150548, 231168, 260096],
  [29023, 110228, 147696, 150548, 261888]]

def data_5_20 : List (List Nat) := [
  [29023, 110228, 150548, 150772, 261888],
  [29023, 110228, 150548, 159968, 231168],
  [29023, 110228, 150548, 164064, 261888],
  [29023, 110228, 150548, 164068, 261888],
  [29023, 110228, 150548, 168000, 231168],
  [29023, 110228, 150548, 168160, 231168],
  [29023, 110228, 150548, 168160, 249620],
  [29023, 110228, 150548, 168160, 261888],
  [29023, 110228, 150548, 168164, 231168],
  [29023, 110228, 150548, 168166, 221432, 237312],
  [29023, 110228, 150548, 168422, 221432, 261888],
  [29023, 110228, 150548, 172007, 221432, 261888]]

def data_5_21 : List (List Nat) := [
  [29023, 110228, 150548, 186608, 231168],
  [29023, 110228, 150548, 187636, 231168],
  [29023, 110228, 150548, 196832, 261888],
  [29023, 110228, 150548, 205040, 261888],
  [29023, 110228, 150548, 221408, 261888],
  [29023, 110228, 150548, 231168, 233696],
  [29023, 110228, 150548, 231168, 235488],
  [29023, 110228, 150548, 231168, 243952],
  [29023, 110228, 150548, 231168, 245492],
  [29023, 110228, 150548, 231168, 260160],
  [29023, 110228, 150548, 231168, 260320],
  [29023, 110228, 150548, 231168, 260324]]

def data_5_22 : List (List Nat) := [
  [29023, 110228, 150548, 231168, 260336],
  [29023, 110228, 150548, 231168, 261364],
  [29023, 110228, 150548, 231168, 261876],
  [29023, 110228, 150548, 231168, 262112],
  [29023, 110228, 150548, 231232, 260096],
  [29023, 110228, 150548, 231392, 261888],
  [29023, 110228, 150548, 241396, 261888],
  [29023, 110228, 150548, 249620, 260320],
  [29023, 110228, 150548, 260320, 261888],
  [29023, 110228, 150548, 261888, 262112],
  [29023, 110228, 150612, 231168, 260096],
  [29023, 110228, 150772, 168166, 231168, 260320]]

def data_5_23 : List (List Nat) := [
  [29023, 110228, 150772, 168166, 231392, 260096],
  [29023, 110228, 150772, 168166, 261888],
  [29023, 110228, 150772, 221432, 261888],
  [29023, 110228, 150772, 231168, 260096],
  [29023, 110228, 150772, 231168, 261140],
  [29023, 110228, 150772, 231168, 261780],
  [29023, 110228, 150772, 231168, 261888],
  [29023, 110228, 150772, 231392, 260096],
  [29023, 110228, 150772, 241556, 260096],
  [29023, 110228, 150772, 249620, 260096],
  [29023, 110228, 150772, 249844, 260096],
  [29023, 110228, 150772, 260096, 261888]]

def data_5_24 : List (List Nat) := [
  [29023, 110228, 150772, 261888],
  [29023, 110228, 150783, 168166, 221432],
  [29023, 110228, 154710, 221432, 261888],
  [29023, 110228, 158812, 168166, 261888],
  [29023, 110228, 162908, 168166, 231168],
  [29023, 110228, 163071, 168166, 260344],
  [29023, 110228, 163072, 168166, 221432],
  [29023, 110228, 163092, 168166, 221432],
  [29023, 110228, 163167, 168160, 231168],
  [29023, 110228, 168160, 187636, 231168],
  [29023, 110228, 168160, 187638, 231168],
  [29023, 110228, 168166, 187636, 231168]]

def data_5_25 : List (List Nat) := [
  [29023, 110228, 168166, 221432, 261376],
  [29023, 110228, 168166, 221432, 261396],
  [29023, 110228, 169190, 231168, 260344],
  [29023, 110228, 171254, 231168, 260344],
  [29023, 110228, 181488, 231168, 260096],
  [29023, 110228, 183540, 231168, 260096],
  [29023, 110228, 187638, 224508, 261888],
  [29023, 110228, 187638, 247792, 260096],
  [29023, 110228, 216308, 231168, 260096],
  [29023, 110228, 224500, 231168, 260096],
  [29023, 110228, 224508, 231392, 260096],
  [29023, 110228, 224508, 231396, 260096]]

def data_5_26 : List (List Nat) := [
  [29023, 110292, 150548, 231168, 260096],
  [29023, 110484, 131296, 150548, 260096],
  [29023, 110484, 168166, 221432, 261140],
  [29023, 110487, 150548, 168166, 231168],
  [29023, 111232, 168166, 221432, 231168],
  [29023, 111595, 131296, 241556, 260096],
  [29023, 111595, 168166, 221432, 262036],
  [29023, 114390, 150548, 221432, 261888],
  [29023, 114583, 187638, 231168, 260096],
  [29023, 126684, 150548, 168166, 261888],
  [29023, 126877, 150548, 221432, 261888],
  [29023, 126877, 150548, 231168, 260344]]

def data_5_27 : List (List Nat) := [
  [29023, 126877, 224508, 231168, 260096],
  [29023, 129240, 150548, 168166, 231168],
  [29023, 130780, 150548, 168166, 231168],
  [29023, 130847, 150548, 241556, 260096],
  [29023, 130964, 150548, 168166, 221432],
  [29023, 131039, 150548, 168160, 231168],
  [29023, 131296, 150548, 151915, 261888],
  [29023, 131296, 150548, 168068, 231168],
  [29023, 131296, 150548, 221432, 262036],
  [29023, 131296, 150548, 239504, 260096],
  [29023, 131296, 150548, 241556, 260096],
  [29023, 131296, 150548, 241556, 260320]]

def data_5_28 : List (List Nat) := [
  [29023, 131296, 150548, 241556, 261140],
  [29023, 131296, 150548, 241556, 261780],
  [29023, 131296, 150548, 257684, 261888],
  [29023, 131296, 150548, 257940, 260096],
  [29023, 131296, 150772, 241556, 260096],
  [29023, 131296, 224404, 231168, 260096],
  [29023, 131300, 150548, 241556, 260096],
  [29023, 134164, 168166, 221432, 262036],
  [29023, 135266, 150548, 221432, 261888],
  [29023, 135266, 150548, 231168, 260344],
  [29023, 135266, 224508, 231168, 260096],
  [29023, 147560, 187638, 231168, 260096]]

def data_5_29 : List (List Nat) := [
  [29023, 147696, 150548, 241556, 260096],
  [29023, 150548, 151656, 168166, 231168],
  [29023, 150548, 151915, 168160, 231168],
  [29023, 150548, 151915, 231168, 260320],
  [29023, 150548, 164064, 241556, 260096],
  [29023, 150548, 164068, 241556, 260096],
  [29023, 150548, 168160, 221432, 241556],
  [29023, 150548, 168160, 231168, 241556],
  [29023, 150548, 168160, 231168, 257684],
  [29023, 150548, 168160, 231168, 261780],
  [29023, 150548, 168160, 241556, 260096],
  [29023, 150548, 168164, 231168, 261780]]

def data_5_30 : List (List Nat) := [
  [29023, 150548, 168166, 221432, 235396],
  [29023, 150548, 168166, 221432, 245652],
  [29023, 150548, 168166, 221432, 262020],
  [29023, 150548, 168166, 221432, 262032],
  [29023, 150548, 168166, 221432, 262036],
  [29023, 150548, 168166, 224508, 262036],
  [29023, 150548, 168166, 225528, 241556],
  [29023, 150548, 168166, 231168, 260200],
  [29023, 150548, 168166, 231168, 260312],
  [29023, 150548, 168166, 231168, 261852],
  [29023, 150548, 168166, 241556, 260184],
  [29023, 150548, 187638, 221432, 262036]]

def data_5_31 : List (List Nat) := [
  [29023, 150548, 196832, 241556, 260096],
  [29023, 150548, 205040, 231168, 261780],
  [29023, 150548, 205040, 241556, 260096],
  [29023, 150548, 221408, 231168, 261780],
  [29023, 150548, 221408, 241556, 260096],
  [29023, 150548, 221424, 231168, 261780],
  [29023, 150548, 231168, 241556, 260320],
  [29023, 150548, 231168, 257684, 260320],
  [29023, 150772, 151915, 231168, 260096],
  [29023, 150772, 168166, 231168, 261780],
  [29023, 150772, 168166, 241556, 260096],
  [29023, 150772, 221432, 231168, 261780]]

def data_5_32 : List (List Nat) := [
  [29023, 150772, 221432, 241556, 260096],
  [29023, 150772, 231168, 241556, 260096],
  [29023, 150772, 231168, 257684, 260096],
  [29023, 150804, 168166, 221432, 261780],
  [29023, 150911, 168166, 221432, 231168],
  [29023, 154710, 221432, 241556, 260096],
  [29023, 154751, 168166, 221432, 260096],
  [29023, 155007, 168166, 221432, 261888],
  [29023, 155007, 168166, 231168, 260344],
  [29023, 158812, 168166, 231168, 261780],
  [29023, 158812, 168166, 241556, 260096],
  [29023, 162836, 168166, 221432, 241556]]

def data_5_33 : List (List Nat) := [
  [29023, 168166, 183444, 221432, 261888],
  [29023, 168166, 183444, 231168, 260344],
  [29023, 168166, 187412, 221432, 241556],
  [29023, 168166, 221432, 224404, 261888],
  [29023, 168166, 221432, 231168, 260736],
  [29023, 168166, 221432, 231300, 261140],
  [29023, 168166, 221432, 241556, 261120],
  [29023, 168166, 221432, 241556, 261140],
  [29023, 168166, 221432, 257940, 261140],
  [29023, 168166, 222456, 241556, 260096],
  [29023, 168166, 224404, 231168, 260344],
  [29023, 168166, 224508, 231168, 260228]]

def data_5_34 : List (List Nat) := [
  [29023, 168166, 224508, 231300, 260096],
  [29023, 168166, 231168, 257172, 260344],
  [29023, 169190, 221432, 241556, 260096],
  [29023, 187638, 221432, 231168, 260240],
  [29023, 187638, 221432, 239504, 260096],
  [29023, 187638, 231168, 257684, 260344],
  [29023, 187638, 241556, 255992, 260096],
  [29023, 224508, 231168, 260326, 261780],
  [29023, 224508, 235494, 241556, 260096],
  [30975, 110228, 154710, 221432, 260096],
  [30975, 114390, 150548, 221432, 260096],
  [32095, 110228, 168166, 221432, 261888]]

def data_5_35 : List (List Nat) := [
  [32095, 168166, 221432, 241556, 260096],
  [32900, 163167, 168166, 221432, 261888],
  [32964, 110228, 150548, 231168, 260096],
  [37062, 110228, 150548, 221432, 261888],
  [37062, 110228, 221432, 231168, 261140],
  [37062, 150548, 221432, 231168, 261780],
  [37062, 163167, 221432, 231168, 260096],
  [40711, 110228, 154710, 231168, 260096],
  [40711, 110228, 163167, 168166, 261888],
  [40711, 114390, 150548, 231168, 260096],
  [40711, 163167, 168166, 241556, 260096],
  [61919, 150548, 168166, 231168, 260344]]

def data_5_36 : List (List Nat) := [
  [64991, 168166, 221432, 231168, 260096],
  [73872, 163167, 168166, 221432, 261888],
  [73936, 110228, 150548, 231168, 260096],
  [73936, 114390, 150548, 231168, 260096],
  [90328, 110228, 150548, 168166, 261888],
  [90328, 110228, 168166, 231168, 261140],
  [90328, 150548, 168166, 231168, 261780],
  [90328, 150548, 231168, 245494, 260096],
  [90328, 163167, 168166, 231168, 260096],
  [93977, 110228, 163167, 221432, 261888],
  [93977, 163167, 221432, 241556, 260096],
  [94687, 150548, 168166, 221432, 261888]]

def data_5_37 : List (List Nat) := [
  [94687, 150548, 168166, 231168, 260344],
  [97759, 168166, 221432, 231168, 260096],
  [98976, 110228, 168166, 221432, 261888],
  [98976, 168166, 221432, 241556, 260096],
  [107433, 110228, 221432, 231168, 260096],
  [110228, 110292, 150548, 231168, 260096],
  [110228, 114390, 150548, 221432, 261888],
  [110228, 126684, 150548, 168166, 261888],
  [110228, 131039, 131296, 150548, 261888],
  [110228, 131136, 150548, 231168, 260096],
  [110228, 131140, 150548, 231168, 260096],
  [110228, 131296, 150548, 163167, 261888]]

def data_5_38 : List (List Nat) := [
  [110228, 131296, 150548, 231168, 260160],
  [110228, 131296, 150548, 231168, 261792],
  [110228, 131296, 150548, 231232, 260096],
  [110228, 131296, 150548, 233120, 261888],
  [110228, 131296, 150548, 233376, 260096],
  [110228, 131296, 150548, 259935, 261888],
  [110228, 131296, 150548, 260447, 261888],
  [110228, 131296, 150548, 261888, 261983],
  [110228, 131296, 150612, 231168, 260096],
  [110228, 131296, 163167, 221432, 261888],
  [110228, 135238, 150548, 221432, 261888],
  [110228, 135238, 163167, 221432, 261888]]

def data_5_39 : List (List Nat) := [
  [110228, 136518, 168166, 221432, 260096],
  [110228, 146518, 221432, 231168, 260096],
  [110228, 147536, 150548, 231168, 260096],
  [110228, 147536, 154710, 231168, 260096],
  [110228, 150548, 150612, 231168, 260096],
  [110228, 150548, 154710, 221432, 261888],
  [110228, 150548, 155736, 168166, 261888],
  [110228, 150548, 158812, 168166, 261888],
  [110228, 150548, 163167, 231168, 260320],
  [110228, 150548, 163904, 231168, 260096],
  [110228, 150548, 168000, 231168, 260096],
  [110228, 150548, 168006, 221432, 261888]]

def data_5_40 : List (List Nat) := [
  [110228, 150548, 168160, 231168, 233120],
  [110228, 150548, 168160, 231168, 259935],
  [110228, 150548, 168166, 192600, 231168],
  [110228, 150548, 168166, 221272, 261888],
  [110228, 150548, 168166, 221432, 259928],
  [110228, 150548, 168166, 221432, 260440],
  [110228, 150548, 168166, 221432, 261976],
  [110228, 150548, 168166, 221432, 262048],
  [110228, 150548, 168166, 231168, 233383],
  [110228, 150548, 168166, 231168, 258136],
  [110228, 150548, 168166, 231168, 259928],
  [110228, 150548, 168166, 231168, 260160]]

def data_5_41 : List (List Nat) := [
  [110228, 150548, 168166, 231232, 260096],
  [110228, 150548, 168166, 237479, 261888],
  [110228, 150548, 168166, 255832, 260184],
  [110228, 150548, 168166, 255832, 261888],
  [110228, 150548, 168166, 255992, 260184],
  [110228, 150548, 168166, 259928, 260344],
  [110228, 150548, 168166, 260184, 261888],
  [110228, 150548, 168166, 261888, 261976],
  [110228, 150548, 196672, 231168, 260096],
  [110228, 150548, 221248, 231168, 260096],
  [110228, 150548, 221432, 231168, 260160],
  [110228, 150548, 221432, 231232, 260096]]

def data_5_42 : List (List Nat) := [
  [110228, 150548, 221432, 235334, 261888],
  [110228, 150548, 221432, 257977, 261888],
  [110228, 150548, 221432, 260166, 261888],
  [110228, 150548, 221432, 261888, 261958],
  [110228, 150548, 231168, 231232, 260096],
  [110228, 150548, 231168, 233120, 260320],
  [110228, 150548, 231168, 259935, 260320],
  [110228, 150548, 231168, 260096, 260160],
  [110228, 150548, 231168, 260096, 262079],
  [110228, 150548, 231168, 260160],
  [110228, 150548, 231168, 260166, 260344],
  [110228, 150548, 231168, 260184, 260326]]

def data_5_43 : List (List Nat) := [
  [110228, 150548, 231168, 260320, 260447],
  [110228, 150548, 231232, 260096],
  [110228, 150548, 231392, 259935, 260096],
  [110228, 150548, 235334, 255992, 260096],
  [110228, 150548, 235494, 255832, 260096],
  [110228, 150612, 168166, 231168, 260096],
  [110228, 150612, 221432, 231168, 260096],
  [110228, 150612, 231168, 260096],
  [110228, 150772, 163167, 231168, 260096],
  [110228, 150772, 231168, 233120, 260096],
  [110228, 150772, 231168, 259935, 260096],
  [110228, 150772, 231168, 260096, 260447]]

def data_5_44 : List (List Nat) := [
  [110228, 150879, 168166, 221432, 231168],
  [110228, 154710, 168166, 221432, 261888],
  [110228, 154710, 221432, 231168, 260096],
  [110228, 154710, 221432, 231168, 261888],
  [110228, 154710, 221432, 255992, 260096],
  [110228, 154710, 221432, 260096, 261888],
  [110228, 154710, 221432, 261888],
  [110228, 154710, 224508, 231168, 260096],
  [110228, 154710, 231168, 255992, 260096],
  [110228, 154710, 231168, 257788, 260096],
  [110228, 154966, 168166, 221432, 260096],
  [110228, 154966, 221432, 231168, 260096]]

def data_5_45 : List (List Nat) := [
  [110228, 155736, 163167, 168166, 261888],
  [110228, 157016, 168166, 221432, 260096],
  [110228, 158812, 168166, 221432, 261888],
  [110228, 158812, 187638, 231168, 260096],
  [110228, 159068, 168166, 221432, 260096],
  [110228, 161119, 168166, 231168, 260344],
  [110228, 162902, 221432, 231168, 260096],
  [110228, 162908, 168166, 221432, 231168],
  [110228, 162911, 168166, 221432, 260096],
  [110228, 163072, 163167, 168166, 221432],
  [110228, 163167, 168166, 221432, 235264],
  [110228, 163167, 168166, 221432, 259840]]

def data_5_46 : List (List Nat) := [
  [110228, 163167, 168166, 221432, 260352],
  [110228, 163167, 168166, 221432, 261376],
  [110228, 163167, 168166, 221432, 261888],
  [110228, 163167, 168166, 221432, 261908],
  [110228, 163167, 168166, 221432, 262036],
  [110228, 163167, 168166, 225528, 231168],
  [110228, 163167, 168166, 231168, 258296],
  [110228, 163167, 187638, 221432, 261888],
  [110228, 163167, 221408, 231168, 260096],
  [110228, 163167, 221432, 231392, 260096],
  [110228, 163167, 221432, 235494, 261888],
  [110228, 163167, 221432, 245494, 261888]]

def data_5_47 : List (List Nat) := [
  [110228, 163167, 221432, 260326, 261888],
  [110228, 163167, 221432, 261888, 262118],
  [110228, 168006, 221432, 231168, 261140],
  [110228, 168166, 221272, 231168, 261140],
  [110228, 168166, 221432, 231168, 260768],
  [110228, 168166, 221432, 231168, 261212],
  [110228, 168166, 221432, 233376, 261140],
  [110228, 168166, 221432, 235334, 261140],
  [110228, 168166, 221432, 255832, 261140],
  [110228, 168166, 221432, 261471, 261888],
  [110228, 168166, 221432, 261471, 261908],
  [110228, 168166, 222300, 231168, 260096]]

def data_5_48 : List (List Nat) := [
  [110228, 185430, 221432, 231168, 260096],
  [110228, 187478, 221432, 231168, 260096],
  [110228, 187638, 221432, 255832, 260096],
  [110228, 221432, 231168, 260096, 261206],
  [110292, 131296, 150548, 231168, 260096],
  [110292, 150548, 168166, 231168, 260096],
  [110292, 150548, 221432, 231168, 260096],
  [110292, 150548, 231168, 260096],
  [110484, 163167, 168166, 221432, 260096],
  [111595, 114390, 221432, 231168, 260096],
  [112640, 114390, 150548, 221432, 231168],
  [114390, 150548, 221432, 231168, 260096]]

def data_5_49 : List (List Nat) := [
  [114390, 150548, 221432, 231168, 261888],
  [114390, 150548, 221432, 255992, 260096],
  [114390, 150548, 224508, 231168, 260096],
  [114390, 150548, 231168, 255992, 260096],
  [114390, 150548, 231168, 257788, 260096],
  [114390, 221432, 231168, 260096, 261140],
  [126684, 150548, 168166, 221432, 261888],
  [126684, 150548, 231168, 245494, 260096],
  [126684, 168166, 221432, 231168, 261140],
  [126877, 163167, 221432, 231168, 260096],
  [130774, 150548, 221432, 231168, 260096],
  [130780, 150548, 168166, 221432, 231168]]

def data_5_50 : List (List Nat) := [
  [131039, 150548, 231168, 241396, 260096],
  [131039, 163167, 168166, 221432, 261888],
  [131296, 150548, 233120, 241556, 260096],
  [131296, 150548, 241556, 260096, 260447],
  [135238, 163167, 221432, 241556, 260096],
  [135266, 163167, 221432, 231168, 260096],
  [147753, 150548, 221432, 231168, 260096],
  [150548, 155736, 168166, 231168, 261780],
  [150548, 163167, 168166, 221432, 262036],
  [150548, 168134, 221432, 231168, 261780],
  [150548, 168166, 221272, 231168, 261780],
  [150548, 168166, 221400, 231168, 261780]]

def data_5_51 : List (List Nat) := [
  [150548, 168166, 221432, 231168, 261852],
  [150548, 168166, 221432, 233120, 262036],
  [150548, 168166, 221432, 233376, 261780],
  [150548, 168166, 221432, 241556, 261792],
  [150548, 168166, 221432, 255832, 261780],
  [150548, 168166, 231168, 237479, 261780],
  [150548, 168166, 231168, 255832, 261780],
  [150548, 221432, 231168, 245462, 260096],
  [150548, 221432, 231168, 260096, 261846],
  [151915, 154710, 221432, 231168, 260096],
  [151915, 163167, 168166, 221432, 261888],
  [154710, 221432, 231168, 257684, 260096]]

def data_5_52 : List (List Nat) := [
  [154710, 221432, 231168, 260096, 261780],
  [155736, 163167, 168166, 241556, 260096],
  [158812, 168166, 221432, 231168, 261780],
  [161119, 168166, 221432, 241556, 260096],
  [161792, 163167, 168166, 221432, 241556],
  [163167, 167936, 168166, 221432, 241556],
  [163167, 168134, 221432, 231168, 260096],
  [163167, 168166, 221400, 231168, 260096],
  [163167, 168166, 221432, 231168, 260240],
  [163167, 168166, 221432, 231300, 260096],
  [163167, 168166, 221432, 239504, 260096],
  [163167, 168166, 221432, 241556, 260096]]

def data_5_53 : List (List Nat) := [
  [163167, 168166, 221432, 241556, 260344],
  [163167, 168166, 221432, 241556, 261140],
  [163167, 168166, 221432, 241556, 261780],
  [163167, 168166, 221432, 241556, 261888],
  [163167, 168166, 221432, 241556, 262036],
  [163167, 168166, 221432, 249620, 261780],
  [163167, 168166, 221432, 257684, 261888],
  [163167, 168166, 221432, 257940, 260096],
  [163167, 168166, 221432, 260096, 262036],
  [163167, 168166, 221432, 261780, 261888],
  [163167, 168166, 221432, 261888, 262036],
  [163167, 168166, 221432, 261888, 262111]]

def data_5_54 : List (List Nat) := [
  [163167, 221432, 241556, 260096, 260326],
  [168166, 196063, 221432, 231168, 260096],
  [168166, 221432, 228831, 231168, 260096],
  [168166, 221432, 233120, 241556, 261140],
  [168166, 221432, 241556, 260096, 261471],
  [168166, 221432, 241556, 260447, 261140],
  [168166, 221432, 241556, 261140, 261471]]

def data_6_0 : List (List Nat) := [
  [64, 4166, 110228, 150548, 231168, 260096],
  [64, 24664, 110228, 150548, 231168, 260096],
  [64, 29023, 110228, 150548, 231168, 260096],
  [64, 110228, 131296, 150548, 231168, 260096],
  [64, 110228, 150548, 168166, 231168, 260096],
  [64, 110228, 150548, 221432, 231168, 260096],
  [64, 110228, 150548, 231168, 260096],
  [248, 29023, 110228, 150548, 168166, 231168, 260096],
  [255, 29023, 110228, 150548, 168166, 221432],
  [256, 4166, 110228, 150548, 221432, 260096],
  [256, 24664, 110228, 150548, 168166, 260096],
  [256, 29023, 110228, 131296, 150548, 260096]]

def data_6_1 : List (List Nat) := [
  [256, 29023, 110228, 150548, 168166, 221432, 261888],
  [256, 29023, 110228, 168166, 221432, 261140],
  [256, 29023, 150548, 168166, 221432, 261780],
  [256, 110228, 163167, 168166, 221432, 260096],
  [351, 110228, 150548, 168166, 221432, 231168],
  [363, 29023, 150548, 168166, 221432, 231168],
  [1003, 29023, 110228, 168166, 221432, 231168],
  [1792, 29023, 110228, 150548, 168166, 221432, 260096],
  [1799, 29023, 110228, 150548, 168166, 231168],
  [2047, 4166, 110228, 150548, 221432, 231168],
  [2047, 24664, 110228, 150548, 168166, 231168],
  [2047, 29023, 110228, 131296, 150548, 231168]]

def data_6_2 : List (List Nat) := [
  [2047, 29023, 110228, 150548, 168166, 221432, 261888],
  [2047, 29023, 110228, 168166, 224508, 231168],
  [2047, 29023, 110228, 187638, 221432, 231168],
  [2047, 29023, 150548, 168166, 221432, 241556],
  [2047, 110228, 163167, 168166, 221432, 231168],
  [3076, 29023, 110228, 168166, 221432, 231168, 260096],
  [3092, 4166, 110228, 221432, 231168, 260096],
  [3092, 24664, 110228, 168166, 231168, 260096],
  [3092, 29023, 32900, 168166, 221432, 231168, 260096],
  [3092, 29023, 73872, 168166, 221432, 231168, 260096],
  [3092, 29023, 110228, 131296, 168166, 231168, 260096],
  [3092, 29023, 110228, 168166, 221432, 231168, 260096]]

def data_6_3 : List (List Nat) := [
  [3092, 29023, 110228, 168166, 221432, 231168, 261888],
  [3092, 29023, 110228, 168166, 221432, 261888],
  [3092, 29023, 110228, 168166, 231168, 260344],
  [3092, 29023, 131039, 168166, 221432, 231168, 260096],
  [3092, 29023, 168166, 221432, 231168, 261780],
  [3092, 29023, 168166, 221432, 241556, 260096],
  [3092, 32095, 110228, 168166, 221432, 231168, 260096],
  [4166, 24664, 110228, 150548, 231168, 260096],
  [4166, 28672, 110228, 150548, 221432, 231168],
  [4166, 29023, 110228, 131296, 150548, 231168, 260096],
  [4166, 29023, 110228, 150548, 221432, 261888],
  [4166, 29023, 110228, 150548, 231168, 260344]]

def data_6_4 : List (List Nat) := [
  [4166, 29023, 110228, 224508, 231168, 260096],
  [4166, 29023, 150548, 221432, 231168, 261780],
  [4166, 29023, 150548, 221432, 241556, 260096],
  [4166, 30975, 110228, 150548, 221432, 260096],
  [4166, 40711, 110228, 150548, 231168, 260096],
  [4166, 110228, 111595, 221432, 231168, 260096],
  [4166, 110228, 131296, 150548, 231168, 260096],
  [4166, 110228, 150548, 168166, 221432, 261888],
  [4166, 110228, 150548, 221432, 231168, 260096],
  [4166, 110228, 150548, 221432, 231168, 261140],
  [4166, 110228, 150548, 221432, 231168, 261888],
  [4166, 110228, 150548, 221432, 235334, 260096]]

def data_6_5 : List (List Nat) := [
  [4166, 110228, 150548, 221432, 235494, 260096],
  [4166, 110228, 150548, 221432, 241556, 260096],
  [4166, 110228, 150548, 221432, 249620, 260096],
  [4166, 110228, 150548, 221432, 255992, 260096],
  [4166, 110228, 150548, 221432, 260096, 261888],
  [4166, 110228, 150548, 221432, 261888],
  [4166, 110228, 150548, 224508, 231168, 260096],
  [4166, 110228, 150548, 231168, 255992, 260096],
  [4166, 110228, 150548, 231168, 257788, 260096],
  [4166, 110228, 150548, 231168, 260096, 260344],
  [4166, 110228, 154710, 221432, 231168, 260096],
  [4166, 110228, 163167, 221432, 231168, 260096]]

def data_6_6 : List (List Nat) := [
  [4166, 110228, 168166, 221432, 231168, 261140],
  [4166, 110228, 221432, 231168, 260096, 261140],
  [4166, 114390, 150548, 221432, 231168, 260096],
  [4166, 150548, 151915, 221432, 231168, 260096],
  [4166, 150548, 168166, 221432, 231168, 261780],
  [4166, 150548, 221432, 231168, 257684, 260096],
  [4166, 150548, 221432, 231168, 260096, 261780],
  [4326, 29023, 110228, 150548, 221432, 231168, 260096],
  [4422, 110228, 150548, 168166, 221432, 231168, 260096],
  [4422, 110228, 150548, 168166, 221432, 260096],
  [4422, 110228, 150548, 221432, 231168, 260096],
  [12374, 110228, 150548, 221432, 231168, 260096]]

def data_6_7 : List (List Nat) := [
  [12619, 110228, 150548, 168166, 221432, 231168, 260096],
  [19472, 29023, 110228, 168166, 221432, 231168, 260096],
  [19476, 29023, 110228, 168166, 221432, 231168, 260096],
  [20566, 110228, 150548, 221432, 231168, 260096],
  [20566, 110228, 187638, 221432, 231168, 260096],
  [20587, 29023, 150548, 168166, 221432, 260096],
  [20811, 110228, 150548, 168166, 221432, 231168, 260096],
  [24664, 28672, 110228, 150548, 168166, 231168],
  [24664, 29023, 110228, 150548, 168166, 261888],
  [24664, 29023, 110228, 187638, 231168, 260096],
  [24664, 29023, 150548, 168166, 231168, 261780],
  [24664, 29023, 150548, 168166, 241556, 260096]]

def data_6_8 : List (List Nat) := [
  [24664, 30975, 110228, 150548, 168166, 260096],
  [24664, 93977, 110228, 150548, 231168, 260096],
  [24664, 110228, 111595, 168166, 231168, 260096],
  [24664, 110228, 131296, 150548, 231168, 260096],
  [24664, 110228, 150548, 167936, 168166, 231168],
  [24664, 110228, 150548, 168166, 221432, 261888],
  [24664, 110228, 150548, 168166, 231168, 260096],
  [24664, 110228, 150548, 168166, 231168, 260184],
  [24664, 110228, 150548, 168166, 231168, 261140],
  [24664, 110228, 150548, 168166, 231168, 261780],
  [24664, 110228, 150548, 168166, 231168, 261888],
  [24664, 110228, 150548, 168166, 235494, 260096]]

def data_6_9 : List (List Nat) := [
  [24664, 110228, 150548, 168166, 241556, 260096],
  [24664, 110228, 150548, 168166, 249620, 260096],
  [24664, 110228, 150548, 168166, 255832, 260096],
  [24664, 110228, 150548, 168166, 255992, 260096],
  [24664, 110228, 150548, 168166, 260096, 261888],
  [24664, 110228, 150548, 168166, 261888],
  [24664, 110228, 150548, 187638, 231168, 260096],
  [24664, 110228, 150548, 231168, 235494, 260096],
  [24664, 110228, 150548, 231168, 245494, 260096],
  [24664, 110228, 150548, 231168, 260096, 260326],
  [24664, 110228, 158812, 168166, 231168, 260096],
  [24664, 110228, 163167, 168166, 231168, 260096]]

def data_6_10 : List (List Nat) := [
  [24664, 110228, 168166, 221432, 231168, 261140],
  [24664, 110228, 168166, 231168, 260096, 261140],
  [24664, 110228, 187638, 221432, 231168, 260096],
  [24664, 126684, 150548, 168166, 231168, 260096],
  [24664, 150548, 151915, 168166, 231168, 260096],
  [24664, 150548, 168166, 221432, 231168, 261780],
  [24664, 150548, 168166, 231168, 257684, 260096],
  [24664, 150548, 168166, 231168, 260096, 261780],
  [24664, 150548, 168166, 231168, 261780],
  [24668, 110228, 150548, 168166, 231168, 260096],
  [24668, 110228, 168166, 224508, 231168, 260096],
  [24824, 29023, 110228, 150548, 168166, 231168, 260096]]

def data_6_11 : List (List Nat) := [
  [24920, 110228, 150548, 168166, 221432, 260096],
  [24920, 110228, 150548, 168166, 231168, 260096],
  [28672, 29023, 110228, 131296, 150548, 231168],
  [28672, 29023, 150548, 168166, 221432, 241556],
  [28672, 110228, 163167, 168166, 221432, 231168],
  [28742, 110228, 150548, 221432, 231168, 260096],
  [28760, 29023, 110228, 150548, 168166, 231168],
  [28760, 110228, 150548, 168166, 221432, 231168],
  [28760, 110228, 150548, 168166, 231168],
  [28760, 110228, 150548, 168166, 231168, 260096],
  [28760, 110228, 150548, 168166, 231168, 260344],
  [28767, 110228, 150548, 168166, 221432, 260096]]

def data_6_12 : List (List Nat) := [
  [28928, 29023, 110228, 150548, 168166, 221432],
  [29023, 30720, 110228, 150548, 168166, 221432, 231168],
  [29023, 30975, 110228, 131296, 150548, 260096],
  [29023, 30975, 110228, 150548, 168166, 260344],
  [29023, 30975, 110228, 168166, 221432, 261140],
  [29023, 30975, 110228, 168166, 224508, 260096],
  [29023, 30975, 110228, 187638, 221432, 260096],
  [29023, 30975, 150548, 168166, 221432, 261780],
  [29023, 32900, 150548, 168166, 221432, 261888],
  [29023, 32900, 150548, 168166, 231168, 260344],
  [29023, 32900, 168166, 221432, 231168, 261140],
  [29023, 32900, 168166, 224508, 231168, 260096]]

def data_6_13 : List (List Nat) := [
  [29023, 34560, 110228, 150548, 168166, 221432, 260096],
  [29023, 35988, 150548, 168166, 221432, 231168, 260096],
  [29023, 35988, 168166, 221432, 231168, 260096],
  [29023, 35988, 187638, 221432, 231168, 260096],
  [29023, 37062, 110228, 150548, 221432, 231168, 260096],
  [29023, 37062, 150548, 221432, 231168, 260096],
  [29023, 37090, 110228, 150548, 221432, 231168, 260096],
  [29023, 37635, 110228, 168166, 231168, 260096],
  [29023, 38912, 110228, 150548, 168166, 221432, 231168],
  [29023, 40711, 110228, 131296, 150548, 231168, 260096],
  [29023, 40711, 110228, 150548, 168166, 221432, 261888],
  [29023, 40711, 110228, 150548, 168166, 261888]]

def data_6_14 : List (List Nat) := [
  [29023, 40711, 110228, 168166, 231168, 261140],
  [29023, 40711, 110228, 187638, 231168, 260096],
  [29023, 40711, 150548, 168166, 231168, 261780],
  [29023, 40711, 150548, 168166, 241556, 260096],
  [29023, 67328, 110228, 150548, 168166, 221432, 260096],
  [29023, 73872, 131296, 150548, 231168, 260096],
  [29023, 73872, 150548, 168166, 221432, 261888],
  [29023, 73872, 150548, 168166, 231168, 260344],
  [29023, 73872, 187638, 221432, 231168, 260096],
  [29023, 73960, 110228, 150548, 168166, 231168, 260096],
  [29023, 74505, 110228, 221432, 231168, 260096],
  [29023, 76948, 150548, 168166, 221432, 231168, 260096]]

def data_6_15 : List (List Nat) := [
  [29023, 76948, 168166, 221432, 231168, 260096],
  [29023, 76948, 168166, 224508, 231168, 260096],
  [29023, 90328, 110228, 150548, 168166, 231168, 260096],
  [29023, 90328, 150548, 168166, 231168, 260096],
  [29023, 93977, 110228, 150548, 221432, 261888],
  [29023, 93977, 110228, 150548, 231168, 260344],
  [29023, 93977, 110228, 221432, 231168, 261140],
  [29023, 93977, 110228, 224508, 231168, 260096],
  [29023, 93977, 150548, 221432, 231168, 261780],
  [29023, 93977, 150548, 221432, 241556, 260096],
  [29023, 99072, 110228, 168166, 221432, 260096],
  [29023, 100096, 110228, 150548, 168166, 221432, 260096]]

def data_6_16 : List (List Nat) := [
  [29023, 102016, 150548, 168166, 221432, 231168, 260096],
  [29023, 107136, 168166, 221432, 231168, 260096],
  [29023, 108688, 150548, 168166, 231168, 260344],
  [29023, 110228, 111595, 131296, 231168, 260096],
  [29023, 110228, 111595, 168166, 221432, 261888],
  [29023, 110228, 111595, 168166, 231168, 260344],
  [29023, 110228, 129024, 150548, 168166, 221432, 231168],
  [29023, 110228, 130847, 150548, 231168, 260096],
  [29023, 110228, 131296, 150548, 167936, 231168],
  [29023, 110228, 131296, 150548, 167936, 231168, 260096],
  [29023, 110228, 131296, 150548, 168166, 231168, 260096],
  [29023, 110228, 131296, 150548, 168166, 231168, 260320]]

def data_6_17 : List (List Nat) := [
  [29023, 110228, 131296, 150548, 168166, 231168, 261888],
  [29023, 110228, 131296, 150548, 168166, 231392, 260096],
  [29023, 110228, 131296, 150548, 168166, 261888],
  [29023, 110228, 131296, 150548, 221432, 261888],
  [29023, 110228, 131296, 150548, 231168, 235494, 260096],
  [29023, 110228, 131296, 150548, 231168, 260096],
  [29023, 110228, 131296, 150548, 231168, 260320],
  [29023, 110228, 131296, 150548, 231168, 261140],
  [29023, 110228, 131296, 150548, 231168, 261780],
  [29023, 110228, 131296, 150548, 231168, 261888],
  [29023, 110228, 131296, 150548, 231392, 260096],
  [29023, 110228, 131296, 150548, 241556, 260096]]

def data_6_18 : List (List Nat) := [
  [29023, 110228, 131296, 150548, 249620, 260096],
  [29023, 110228, 131296, 150548, 260096, 261888],
  [29023, 110228, 131296, 150548, 261888],
  [29023, 110228, 131296, 150772, 168166, 231168, 260096],
  [29023, 110228, 131296, 150772, 231168, 260096],
  [29023, 110228, 131296, 224508, 231168, 260096],
  [29023, 110228, 131300, 150548, 231168, 260096],
  [29023, 110228, 131300, 224508, 231168, 260096],
  [29023, 110228, 132096, 168166, 231168, 260344],
  [29023, 110228, 132352, 150548, 168166, 221432, 260096],
  [29023, 110228, 132352, 168166, 221432, 260096],
  [29023, 110228, 134144, 168166, 221432, 231168, 260096]]

def data_6_19 : List (List Nat) := [
  [29023, 110228, 134164, 168166, 221432, 231168, 260096],
  [29023, 110228, 135398, 150548, 221432, 231168, 260096],
  [29023, 110228, 147696, 150548, 168166, 231168, 260096],
  [29023, 110228, 147696, 150548, 231168, 260096],
  [29023, 110228, 147696, 187638, 231168, 260096],
  [29023, 110228, 150528, 168166, 221432, 231168, 260096],
  [29023, 110228, 150528, 168166, 221432, 231168, 261888],
  [29023, 110228, 150528, 168166, 221432, 261888],
  [29023, 110228, 150548, 150772, 231168, 260096],
  [29023, 110228, 150548, 155896, 168166, 231168, 260096],
  [29023, 110228, 150548, 161792, 168166, 221432, 231168],
  [29023, 110228, 150548, 164064, 231168, 260096]]

def data_6_20 : List (List Nat) := [
  [29023, 110228, 150548, 164068, 231168, 260096],
  [29023, 110228, 150548, 168160, 168166, 231168],
  [29023, 110228, 150548, 168160, 221432, 231168],
  [29023, 110228, 150548, 168160, 221432, 231168, 260096],
  [29023, 110228, 150548, 168160, 231168],
  [29023, 110228, 150548, 168160, 231168, 260096],
  [29023, 110228, 150548, 168160, 231168, 260344],
  [29023, 110228, 150548, 168166, 186368, 221432, 231168],
  [29023, 110228, 150548, 168166, 196832, 231168, 260096],
  [29023, 110228, 150548, 168166, 205040, 231168, 260096],
  [29023, 110228, 150548, 168166, 221408, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 243712]]

def data_6_21 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 260320],
  [29023, 110228, 150548, 168166, 221432, 231168, 260352],
  [29023, 110228, 150548, 168166, 221432, 231168, 261120],
  [29023, 110228, 150548, 168166, 221432, 231168, 261632],
  [29023, 110228, 150548, 168166, 221432, 231168, 261792],
  [29023, 110228, 150548, 168166, 221432, 231168, 261888],
  [29023, 110228, 150548, 168166, 221432, 231392, 260096],
  [29023, 110228, 150548, 168166, 221432, 233376, 260096],
  [29023, 110228, 150548, 168166, 221432, 235264],
  [29023, 110228, 150548, 168166, 221432, 235264, 260096],
  [29023, 110228, 150548, 168166, 221432, 235494, 261888]]

def data_6_22 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 221432, 259840],
  [29023, 110228, 150548, 168166, 221432, 260352],
  [29023, 110228, 150548, 168166, 221432, 261888],
  [29023, 110228, 150548, 168166, 221432, 261908],
  [29023, 110228, 150548, 168166, 221432, 262036],
  [29023, 110228, 150548, 168166, 221432, 262136],
  [29023, 110228, 150548, 168166, 221688, 231168, 260096],
  [29023, 110228, 150548, 168166, 222456, 231168, 260096],
  [29023, 110228, 150548, 168166, 223480, 231168, 260096],
  [29023, 110228, 150548, 168166, 224508, 261888],
  [29023, 110228, 150548, 168166, 225273, 231168, 260096],
  [29023, 110228, 150548, 168166, 225528, 231168]]

def data_6_23 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 225528, 231168, 260096],
  [29023, 110228, 150548, 168166, 231168, 258296],
  [29023, 110228, 150548, 168166, 231168, 260184],
  [29023, 110228, 150548, 168166, 231168, 260320],
  [29023, 110228, 150548, 168166, 231168, 260344],
  [29023, 110228, 150548, 168166, 231168, 261372],
  [29023, 110228, 150548, 168166, 231168, 261884],
  [29023, 110228, 150548, 168166, 231168, 262136],
  [29023, 110228, 150548, 168166, 231392, 260096],
  [29023, 110228, 150548, 168166, 249620, 260344],
  [29023, 110228, 150548, 168166, 255992, 261888],
  [29023, 110228, 150548, 168166, 257788, 261888]]

def data_6_24 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 260344, 261888],
  [29023, 110228, 150548, 168166, 261888, 262136],
  [29023, 110228, 150548, 168422, 221432, 231168, 260096],
  [29023, 110228, 150548, 169190, 221432, 231168, 260096],
  [29023, 110228, 150548, 172007, 221432, 231168, 260096],
  [29023, 110228, 150548, 187638, 221432, 261888],
  [29023, 110228, 150548, 187638, 231168, 260344],
  [29023, 110228, 150548, 196832, 231168, 260096],
  [29023, 110228, 150548, 205040, 231168, 260096],
  [29023, 110228, 150548, 221408, 231168, 260096],
  [29023, 110228, 150548, 221432, 231168, 260320],
  [29023, 110228, 150548, 221432, 231392, 260096]]

def data_6_25 : List (List Nat) := [
  [29023, 110228, 150548, 221432, 235494, 261888],
  [29023, 110228, 150548, 221432, 245494, 261888],
  [29023, 110228, 150548, 221432, 260326, 261888],
  [29023, 110228, 150548, 221432, 261888, 262118],
  [29023, 110228, 150548, 231168, 231392, 260096],
  [29023, 110228, 150548, 231168, 235494, 260344],
  [29023, 110228, 150548, 231168, 241396, 260096],
  [29023, 110228, 150548, 231168, 245494, 260344],
  [29023, 110228, 150548, 231168, 260096, 260320],
  [29023, 110228, 150548, 231168, 260320],
  [29023, 110228, 150548, 231168, 260326, 260344],
  [29023, 110228, 150772, 168166, 221432, 231168, 260096]]

def data_6_26 : List (List Nat) := [
  [29023, 110228, 150772, 168166, 231168, 260096],
  [29023, 110228, 150772, 221432, 231168, 260096],
  [29023, 110228, 150772, 231168, 260096],
  [29023, 110228, 150804, 168166, 221432, 231168, 260096],
  [29023, 110228, 150804, 168166, 221432, 260096],
  [29023, 110228, 154710, 168166, 221432, 231168, 260096],
  [29023, 110228, 154710, 221432, 231168, 260096],
  [29023, 110228, 155007, 168166, 221432, 231168, 260096],
  [29023, 110228, 158812, 168166, 231168, 260096],
  [29023, 110228, 162836, 168166, 221432, 231168],
  [29023, 110228, 163071, 168166, 221432, 260096],
  [29023, 110228, 163167, 168166, 221432, 261888]]

def data_6_27 : List (List Nat) := [
  [29023, 110228, 163167, 168166, 231168, 260344],
  [29023, 110228, 168166, 187412, 221432, 231168],
  [29023, 110228, 168166, 187638, 221432, 261888],
  [29023, 110228, 168166, 187638, 231168, 260344],
  [29023, 110228, 168166, 221432, 224508, 261888],
  [29023, 110228, 168166, 221432, 231168, 261120],
  [29023, 110228, 168166, 221432, 231168, 261140],
  [29023, 110228, 168166, 221432, 231168, 261372],
  [29023, 110228, 168166, 221432, 235494, 261140],
  [29023, 110228, 168166, 221432, 241556, 261140],
  [29023, 110228, 168166, 221432, 249620, 261140],
  [29023, 110228, 168166, 221432, 255992, 261140]]

def data_6_28 : List (List Nat) := [
  [29023, 110228, 168166, 221432, 261140, 261888],
  [29023, 110228, 168166, 221432, 261140, 261908],
  [29023, 110228, 168166, 222456, 231168, 260096],
  [29023, 110228, 168166, 224508, 231168, 260096],
  [29023, 110228, 168166, 224508, 231168, 260344],
  [29023, 110228, 168166, 224508, 235494, 260096],
  [29023, 110228, 168166, 224508, 255992, 260096],
  [29023, 110228, 168166, 231168, 260096, 261372],
  [29023, 110228, 168166, 231168, 260344, 261140],
  [29023, 110228, 168166, 231168, 260344, 261372],
  [29023, 110228, 169190, 221432, 231168, 260096],
  [29023, 110228, 171254, 221432, 231168, 260096]]

def data_6_29 : List (List Nat) := [
  [29023, 110228, 186368, 187638, 221432, 231168],
  [29023, 110228, 187638, 221432, 231168, 260096],
  [29023, 110228, 187638, 221432, 235494, 260096],
  [29023, 110228, 187638, 221432, 255992, 260096],
  [29023, 110228, 187638, 224508, 231168, 260096],
  [29023, 110228, 187638, 231168, 255992, 260096],
  [29023, 110228, 187638, 231168, 257788, 260096],
  [29023, 110228, 221432, 231168, 260096, 261366],
  [29023, 110228, 221432, 231168, 260326, 261140],
  [29023, 110228, 224508, 231168, 235494, 260096],
  [29023, 110228, 224508, 231168, 245494, 260096],
  [29023, 110228, 224508, 231168, 260096, 260326]]

def data_6_30 : List (List Nat) := [
  [29023, 110484, 150548, 168166, 221432, 231168, 260096],
  [29023, 110484, 150548, 168166, 221432, 260096],
  [29023, 111595, 168166, 221432, 231168, 261780],
  [29023, 111595, 168166, 221432, 241556, 260096],
  [29023, 114390, 150548, 168166, 221432, 231168, 260096],
  [29023, 114390, 150548, 221432, 231168, 260096],
  [29023, 114583, 150548, 168166, 221432, 231168, 260096],
  [29023, 114583, 150548, 168166, 231168, 260096],
  [29023, 126684, 150548, 168166, 231168, 260096],
  [29023, 126877, 150548, 221432, 231168, 260096],
  [29023, 130708, 150548, 168166, 221432, 231168],
  [29023, 131039, 150548, 168166, 221432, 261888]]

def data_6_31 : List (List Nat) := [
  [29023, 131039, 150548, 168166, 231168, 260344],
  [29023, 131296, 150548, 151915, 231168, 260096],
  [29023, 131296, 150548, 168166, 231168, 261780],
  [29023, 131296, 150548, 168166, 241556, 260096],
  [29023, 131296, 150548, 221432, 231168, 261780],
  [29023, 131296, 150548, 221432, 241556, 260096],
  [29023, 131296, 150548, 231168, 241556, 260096],
  [29023, 131296, 150548, 231168, 257684, 260096],
  [29023, 131296, 150548, 241556, 260096],
  [29023, 132096, 168166, 221432, 241556, 260096],
  [29023, 134164, 168166, 221432, 241556, 260096],
  [29023, 135266, 150548, 221432, 231168, 260096]]

def data_6_32 : List (List Nat) := [
  [29023, 147560, 150548, 168166, 231168, 260096],
  [29023, 150548, 151915, 168166, 221432, 261888],
  [29023, 150548, 151915, 168166, 231168, 260344],
  [29023, 150548, 167936, 168166, 221432, 241556],
  [29023, 150548, 168068, 168166, 221432, 231168],
  [29023, 150548, 168166, 221432, 231168, 245396],
  [29023, 150548, 168166, 221432, 231168, 260228],
  [29023, 150548, 168166, 221432, 231168, 260240],
  [29023, 150548, 168166, 221432, 231168, 261780],
  [29023, 150548, 168166, 221432, 231168, 262036],
  [29023, 150548, 168166, 221432, 231300, 260096],
  [29023, 150548, 168166, 221432, 235494, 261780]]

def data_6_33 : List (List Nat) := [
  [29023, 150548, 168166, 221432, 239504, 260096],
  [29023, 150548, 168166, 221432, 241556, 260096],
  [29023, 150548, 168166, 221432, 241556, 260344],
  [29023, 150548, 168166, 221432, 241556, 261140],
  [29023, 150548, 168166, 221432, 241556, 261780],
  [29023, 150548, 168166, 221432, 241556, 261888],
  [29023, 150548, 168166, 221432, 241556, 262036],
  [29023, 150548, 168166, 221432, 249620, 261780],
  [29023, 150548, 168166, 221432, 255992, 261780],
  [29023, 150548, 168166, 221432, 257684, 261888],
  [29023, 150548, 168166, 221432, 257940, 260096],
  [29023, 150548, 168166, 221432, 260096, 262036]]

def data_6_34 : List (List Nat) := [
  [29023, 150548, 168166, 221432, 261780, 261888],
  [29023, 150548, 168166, 221432, 261780, 262036],
  [29023, 150548, 168166, 221432, 261888, 262036],
  [29023, 150548, 168166, 221432, 262036],
  [29023, 150548, 168166, 224508, 231168, 261780],
  [29023, 150548, 168166, 224508, 241556, 260096],
  [29023, 150548, 168166, 231168, 241556, 260344],
  [29023, 150548, 168166, 231168, 255992, 261780],
  [29023, 150548, 168166, 231168, 257684, 260344],
  [29023, 150548, 168166, 231168, 257788, 261780],
  [29023, 150548, 168166, 231168, 260344, 261780],
  [29023, 150548, 168166, 231168, 261780, 261884]]

def data_6_35 : List (List Nat) := [
  [29023, 150548, 168166, 241556, 255992, 260096],
  [29023, 150548, 168166, 241556, 257788, 260096],
  [29023, 150548, 168166, 241556, 258044, 260096],
  [29023, 150548, 168166, 241556, 260096, 260344],
  [29023, 150548, 187638, 221432, 231168, 261780],
  [29023, 150548, 187638, 221432, 241556, 260096],
  [29023, 150548, 221432, 231168, 235494, 261780],
  [29023, 150548, 221432, 231168, 245494, 261780],
  [29023, 150548, 221432, 231168, 260326, 261780],
  [29023, 150548, 221432, 231168, 261780, 261878],
  [29023, 150548, 221432, 235494, 241556, 260096],
  [29023, 150548, 221432, 241556, 245494, 260096]]

def data_6_36 : List (List Nat) := [
  [29023, 150548, 221432, 241556, 245750, 260096],
  [29023, 150548, 221432, 241556, 260096, 260326],
  [29023, 151915, 168166, 221432, 231168, 261140],
  [29023, 151915, 168166, 224508, 231168, 260096],
  [29023, 151915, 187638, 221432, 231168, 260096],
  [29023, 155007, 168166, 221432, 231168, 260096],
  [29023, 163167, 168166, 221432, 241556, 260096],
  [29023, 168166, 183444, 221432, 231168, 260096],
  [29023, 168166, 187638, 221432, 241556, 260096],
  [29023, 168166, 221432, 224404, 231168, 260096],
  [29023, 168166, 221432, 224508, 231168, 261780],
  [29023, 168166, 221432, 224508, 241556, 260096]]

def data_6_37 : List (List Nat) := [
  [29023, 168166, 221432, 231168, 241556, 261140],
  [29023, 168166, 221432, 231168, 257684, 261140],
  [29023, 168166, 221432, 241556, 260096, 261140],
  [29023, 168166, 221432, 241556, 261140],
  [29023, 168166, 224508, 231168, 241556, 260096],
  [29023, 168166, 224508, 231168, 257684, 260096],
  [29023, 168166, 224508, 231168, 260096, 261780],
  [29023, 187638, 221432, 231168, 241556, 260096],
  [29023, 187638, 221432, 231168, 257684, 260096],
  [29023, 187638, 221432, 231168, 260096, 261780],
  [30975, 110228, 163167, 168166, 221432, 260096],
  [32095, 110228, 150548, 168166, 221432, 231168, 260096]]

def data_6_38 : List (List Nat) := [
  [32095, 110228, 168166, 221432, 231168, 260096],
  [32900, 163167, 168166, 221432, 231168, 260096],
  [37062, 110228, 150548, 221432, 231168, 260096],
  [40711, 110228, 163167, 168166, 231168, 260096],
  [61919, 150548, 168166, 221432, 231168, 260096],
  [73872, 163167, 168166, 221432, 231168, 260096],
  [90328, 110228, 150548, 168166, 231168, 260096],
  [93977, 110228, 163167, 221432, 231168, 260096],
  [94687, 150548, 168166, 221432, 231168, 260096],
  [98976, 110228, 168166, 221432, 231168, 260096],
  [110228, 114390, 150548, 221432, 231168, 260096],
  [110228, 126684, 150548, 168166, 231168, 260096]]

def data_6_39 : List (List Nat) := [
  [110228, 131039, 131296, 150548, 231168, 260096],
  [110228, 131039, 150548, 168166, 221432, 261888],
  [110228, 131039, 168166, 221432, 231168, 261140],
  [110228, 131296, 150548, 163167, 231168, 260096],
  [110228, 131296, 150548, 231168, 233120, 260096],
  [110228, 131296, 150548, 231168, 259935, 260096],
  [110228, 131296, 150548, 231168, 260096, 260447],
  [110228, 131296, 163167, 221432, 231168, 260096],
  [110228, 132352, 163167, 168166, 221432, 260096],
  [110228, 135238, 150548, 221432, 231168, 260096],
  [110228, 135238, 163167, 221432, 231168, 260096],
  [110228, 150548, 154710, 221432, 231168, 260096]]

def data_6_40 : List (List Nat) := [
  [110228, 150548, 155736, 168166, 231168, 260096],
  [110228, 150548, 158812, 168166, 231168, 260096],
  [110228, 150548, 163167, 168166, 221432, 261888],
  [110228, 150548, 168006, 221432, 231168, 260096],
  [110228, 150548, 168166, 221272, 231168, 260096],
  [110228, 150548, 168166, 221432, 231168, 260184],
  [110228, 150548, 168166, 221432, 231168, 261792],
  [110228, 150548, 168166, 221432, 233120, 261888],
  [110228, 150548, 168166, 221432, 233376, 260096],
  [110228, 150548, 168166, 221432, 235334, 260096],
  [110228, 150548, 168166, 221432, 255832, 260096],
  [110228, 150548, 168166, 221432, 259935, 261888]]

def data_6_41 : List (List Nat) := [
  [110228, 150548, 168166, 221432, 260447, 261888],
  [110228, 150548, 168166, 221432, 261888, 261983],
  [110228, 150548, 168166, 231168, 233120, 260344],
  [110228, 150548, 168166, 231168, 237479, 260096],
  [110228, 150548, 168166, 231168, 255832, 260096],
  [110228, 150548, 168166, 231168, 259935, 260344],
  [110228, 150548, 168166, 231168, 260096, 260184],
  [110228, 150548, 221432, 231168, 235334, 260096],
  [110228, 150548, 221432, 231168, 257977, 260096],
  [110228, 150548, 221432, 231168, 260096, 260166],
  [110228, 154710, 168166, 221432, 231168, 260096],
  [110228, 154710, 221432, 231168, 260096]]

def data_6_42 : List (List Nat) := [
  [110228, 155736, 163167, 168166, 231168, 260096],
  [110228, 158812, 168166, 221432, 231168, 260096],
  [110228, 161119, 168166, 221432, 231168, 260096],
  [110228, 161792, 163167, 168166, 221432, 231168],
  [110228, 163167, 167936, 168166, 221432, 231168],
  [110228, 163167, 168166, 221432, 231168, 260096],
  [110228, 163167, 168166, 221432, 231168, 260344],
  [110228, 163167, 168166, 221432, 231168, 261140],
  [110228, 163167, 168166, 221432, 231168, 261780],
  [110228, 163167, 168166, 221432, 231168, 261888],
  [110228, 163167, 168166, 221432, 235494, 260096],
  [110228, 163167, 168166, 221432, 241556, 260096]]

def data_6_43 : List (List Nat) := [
  [110228, 163167, 168166, 221432, 249620, 260096],
  [110228, 163167, 168166, 221432, 255992, 260096],
  [110228, 163167, 168166, 221432, 260096, 261888],
  [110228, 163167, 168166, 221432, 261888],
  [110228, 163167, 168166, 231168, 255992, 260096],
  [110228, 163167, 187638, 221432, 231168, 260096],
  [110228, 163167, 221432, 231168, 235494, 260096],
  [110228, 163167, 221432, 231168, 245494, 260096],
  [110228, 163167, 221432, 231168, 260096, 260326],
  [110228, 168166, 221432, 231168, 233120, 261140],
  [110228, 168166, 221432, 231168, 259935, 261140],
  [110228, 168166, 221432, 231168, 260096, 261471]]

def data_6_44 : List (List Nat) := [
  [110228, 168166, 221432, 231168, 260447, 261140],
  [110228, 168166, 221432, 231168, 261140, 261471],
  [110228, 168166, 224508, 231168, 233120, 260096],
  [110228, 168166, 224508, 231168, 259935, 260096],
  [110228, 187638, 221432, 231168, 233120, 260096],
  [110228, 187638, 221432, 231168, 259935, 260096],
  [110228, 187638, 221432, 231168, 260096, 260447],
  [114390, 150548, 168166, 221432, 231168, 260096],
  [114390, 150548, 221432, 231168, 260096],
  [126684, 150548, 168166, 221432, 231168, 260096],
  [131039, 150548, 168166, 221432, 231168, 261780],
  [131039, 150548, 221432, 231168, 245494, 260096]]

def data_6_45 : List (List Nat) := [
  [131039, 163167, 168166, 221432, 231168, 260096],
  [150548, 163167, 168166, 221432, 231168, 261780],
  [150548, 163167, 168166, 221432, 241556, 260096],
  [150548, 168166, 221432, 231168, 233120, 261780],
  [150548, 168166, 221432, 231168, 259935, 261780],
  [150548, 168166, 221432, 231168, 260447, 261780],
  [150548, 168166, 221432, 231168, 261780, 262111],
  [150548, 168166, 221432, 233120, 241556, 260096],
  [150548, 168166, 221432, 241556, 260096, 260447],
  [151915, 163167, 168166, 221432, 231168, 260096],
  [163167, 168166, 221432, 231168, 241556, 260096],
  [163167, 168166, 221432, 231168, 257684, 260096]]

def data_6_46 : List (List Nat) := [
  [163167, 168166, 221432, 231168, 260096, 261780],
  [163167, 168166, 221432, 231168, 260096, 262111],
  [163167, 168166, 221432, 241556, 260096]]

def data_7_0 : List (List Nat) := [
  [256, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [256, 29023, 110228, 150548, 168166, 221432, 260096],
  [2047, 29023, 110228, 150548, 168166, 221432, 231168],
  [2047, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [3092, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [3092, 29023, 110228, 168166, 221432, 231168, 260096],
  [4166, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [4166, 29023, 110228, 150548, 221432, 231168, 260096],
  [4166, 110228, 150548, 168166, 221432, 231168, 260096],
  [4166, 110228, 150548, 221432, 231168, 260096],
  [8212, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [16404, 29023, 110228, 150548, 168166, 221432, 231168, 260096]]

def data_7_1 : List (List Nat) := [
  [24664, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [24664, 29023, 110228, 150548, 168166, 231168, 260096],
  [24664, 110228, 150548, 168166, 221432, 231168, 260096],
  [24664, 110228, 150548, 168166, 231168, 260096],
  [28672, 29023, 110228, 150548, 168166, 221432, 231168],
  [28672, 29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 30975, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 30975, 110228, 150548, 168166, 221432, 260096],
  [29023, 32900, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 32900, 150548, 168166, 221432, 231168, 260096],
  [29023, 40711, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 40711, 110228, 150548, 168166, 231168, 260096]]

def data_7_2 : List (List Nat) := [
  [29023, 73872, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 73872, 150548, 168166, 221432, 231168, 260096],
  [29023, 93977, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 93977, 110228, 150548, 221432, 231168, 260096],
  [29023, 99840, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 108544, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 111595, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 111595, 168166, 221432, 231168, 260096],
  [29023, 110228, 131039, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 131076, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 131296, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 131296, 150548, 168166, 231168, 260096]]

def data_7_3 : List (List Nat) := [
  [29023, 110228, 131296, 150548, 221432, 231168, 260096],
  [29023, 110228, 131296, 150548, 231168, 260096],
  [29023, 110228, 132096, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 132096, 168166, 221432, 231168, 260096],
  [29023, 110228, 147472, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 149504, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 151915, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 163167, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 163840, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 167936, 168166, 221432, 231168],
  [29023, 110228, 150548, 167936, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 187638, 221432, 231168, 260096]]

def data_7_4 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 193023, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 196608, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 221184, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 224508, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 225791, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 229376, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 233120, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 235494, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 241556, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 245494, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 249620, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 255992, 260096]]

def data_7_5 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 221432, 231168, 257684, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 257788, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 258302, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 259935, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 260326],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 260344],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 260447],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 261140],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 261780],
  [29023, 110228, 150548, 168166, 221432, 231168, 260096, 261888],
  [29023, 110228, 150548, 168166, 221432, 231168, 260344]]

def data_7_6 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 221432, 231168, 261140],
  [29023, 110228, 150548, 168166, 221432, 231168, 261780],
  [29023, 110228, 150548, 168166, 221432, 231168, 261888],
  [29023, 110228, 150548, 168166, 221432, 235494, 260096],
  [29023, 110228, 150548, 168166, 221432, 241556, 260096],
  [29023, 110228, 150548, 168166, 221432, 249620, 260096],
  [29023, 110228, 150548, 168166, 221432, 255992, 260096],
  [29023, 110228, 150548, 168166, 221432, 260096, 261888],
  [29023, 110228, 150548, 168166, 221432, 261888],
  [29023, 110228, 150548, 168166, 224508, 231168, 260096],
  [29023, 110228, 150548, 168166, 231168, 255992, 260096],
  [29023, 110228, 150548, 168166, 231168, 257788, 260096]]

def data_7_7 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 231168, 260096, 260344],
  [29023, 110228, 150548, 168166, 231168, 260344],
  [29023, 110228, 150548, 187638, 221432, 231168, 260096],
  [29023, 110228, 150548, 221432, 231168, 235494, 260096],
  [29023, 110228, 150548, 221432, 231168, 245494, 260096],
  [29023, 110228, 150548, 221432, 231168, 260096, 260326],
  [29023, 110228, 163167, 168166, 221432, 231168, 260096],
  [29023, 110228, 168166, 187638, 221432, 231168, 260096],
  [29023, 110228, 168166, 221432, 224508, 231168, 260096],
  [29023, 110228, 168166, 221432, 231168, 260096, 261140],
  [29023, 110228, 168166, 221432, 231168, 261140],
  [29023, 110228, 168166, 224508, 231168, 260096]]

def data_7_8 : List (List Nat) := [
  [29023, 110228, 187638, 221432, 231168, 260096],
  [29023, 131039, 150548, 168166, 221432, 231168, 260096],
  [29023, 150548, 151915, 168166, 221432, 231168, 260096],
  [29023, 150548, 168166, 221432, 231168, 241556, 260096],
  [29023, 150548, 168166, 221432, 231168, 257684, 260096],
  [29023, 150548, 168166, 221432, 231168, 260096, 261780],
  [29023, 150548, 168166, 221432, 231168, 261780],
  [29023, 150548, 168166, 221432, 241556, 260096],
  [110228, 131039, 150548, 168166, 221432, 231168, 260096],
  [110228, 150548, 163167, 168166, 221432, 231168, 260096],
  [110228, 150548, 168166, 221432, 231168, 233120, 260096],
  [110228, 150548, 168166, 221432, 231168, 259935, 260096]]

def data_7_9 : List (List Nat) := [
  [110228, 150548, 168166, 221432, 231168, 260096, 260447],
  [110228, 163167, 168166, 221432, 231168, 260096]]

def data_8_0 : List (List Nat) := [
  [29023, 110228, 150548, 168166, 221432, 231168, 260096]]

inductive SearchTree where
  | leaf (entries : List (List Nat))
  | branch (pivot : List Nat) (left right : SearchTree)

def SearchTree.entries : SearchTree → List (List Nat)
  | .leaf xs => xs
  | .branch _ left right => left.entries ++ right.entries

def stateLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else stateLe as bs

def SearchTree.contains (key : List Nat) : SearchTree → Bool
  | .leaf xs => xs.contains key
  | .branch pivot left right =>
      if stateLe key pivot then left.contains key else right.contains key

lemma SearchTree.mem_of_contains {key : List Nat} {tree : SearchTree}
    (h : tree.contains key = true) : key ∈ tree.entries := by
  induction tree with
  | leaf xs => exact List.contains_iff_mem.1 h
  | branch pivot left right ihLeft ihRight =>
    by_cases hle : stateLe key pivot = true
    · exact List.mem_append_left _ (ihLeft (by simpa [SearchTree.contains, hle] using h))
    · exact List.mem_append_right _ (ihRight (by simpa [SearchTree.contains, hle] using h))

def searchTree : Nat → SearchTree
  | 3 => .branch [110292, 150548, 261888] (.leaf data_3_0) (.leaf data_3_1)
  | 4 => .branch [110228, 131296, 150612, 261888] (.branch [28992, 110228, 150548, 261888] (.branch [4166, 110228, 150548, 261952] (.branch [255, 110228, 154710, 221432] (.leaf data_4_0) (.leaf data_4_1)) (.branch [16724, 110228, 150772, 260096] (.leaf data_4_2) (.leaf data_4_3))) (.branch [29023, 110495, 150548, 231168] (.branch [29023, 110228, 150548, 261952] (.leaf data_4_4) (.leaf data_4_5)) (.branch [29023, 155007, 168160, 231168] (.leaf data_4_6) (.branch [61919, 150548, 168160, 231168] (.leaf data_4_7) (.leaf data_4_8))))) (.branch [110228, 150772, 261888, 261983] (.branch [110228, 150548, 259904, 260320] (.branch [110228, 150548, 231168, 260160] (.leaf data_4_9) (.leaf data_4_10)) (.branch [110228, 150612, 221432, 261888] (.leaf data_4_11) (.leaf data_4_12))) (.branch [111302, 221432, 231168, 260096] (.branch [110228, 183380, 231168, 260096] (.leaf data_4_13) (.leaf data_4_14)) (.branch [150548, 151915, 231232, 260096] (.leaf data_4_15) (.branch [163167, 168166, 225528, 241556] (.leaf data_4_16) (.leaf data_4_17)))))
  | 5 => .branch [29023, 126877, 150548, 231168, 260344] (.branch [28736, 110228, 150548, 231168, 260320] (.branch [4166, 110228, 162836, 221432, 231168] (.branch [2047, 29023, 131296, 150548, 241556] (.branch [64, 110228, 150548, 231168, 261888] (.leaf data_5_0) (.branch [255, 24664, 110228, 150548, 168166] (.leaf data_5_1) (.leaf data_5_2))) (.branch [3220, 29023, 131296, 168166, 231168, 260096] (.leaf data_5_3) (.branch [4166, 110228, 150548, 221432, 261888] (.leaf data_5_4) (.leaf data_5_5)))) (.branch [24664, 110228, 131296, 150548, 261888] (.branch [4422, 110228, 168166, 221432, 261140] (.leaf data_5_6) (.branch [16468, 110228, 150548, 231168, 260096] (.leaf data_5_7) (.leaf data_5_8))) (.branch [24664, 130708, 150548, 168166, 231168] (.branch [24664, 110228, 150548, 260326, 261888] (.leaf data_5_9) (.leaf data_5_10)) (.branch [24668, 110228, 187638, 231168, 260096] (.leaf data_5_11) (.leaf data_5_12))))) (.branch [29023, 110228, 147696, 150548, 261888] (.branch [29023, 37062, 150548, 221432, 261888] (.branch [28760, 110228, 162908, 168166, 231168] (.leaf data_5_13) (.branch [28928, 131039, 150548, 168166, 221432] (.leaf data_5_14) (.leaf data_5_15))) (.branch [29023, 109716, 168166, 231168, 260344] (.branch [29023, 76948, 168166, 221432, 261888] (.leaf data_5_16) (.leaf data_5_17)) (.branch [29023, 110228, 131296, 150548, 260352] (.leaf data_5_18) (.leaf data_5_19)))) (.branch [29023, 110228, 150772, 168166, 231168, 260320] (.branch [29023, 110228, 150548, 172007, 221432, 261888] (.leaf data_5_20) (.branch [29023, 110228, 150548, 231168, 260324] (.leaf data_5_21) (.leaf data_5_22))) (.branch [29023, 110228, 168166, 187636, 231168] (.branch [29023, 110228, 150772, 260096, 261888] (.leaf data_5_23) (.leaf data_5_24)) (.branch [29023, 110228, 224508, 231396, 260096] (.leaf data_5_25) (.leaf data_5_26)))))) (.branch [110228, 150548, 168166, 231168, 260160] (.branch [29023, 168166, 224508, 231168, 260228] (.branch [29023, 150548, 168164, 231168, 261780] (.branch [29023, 131296, 150548, 241556, 260320] (.leaf data_5_27) (.branch [29023, 147560, 187638, 231168, 260096] (.leaf data_5_28) (.leaf data_5_29))) (.branch [29023, 150772, 221432, 231168, 261780] (.branch [29023, 150548, 187638, 221432, 262036] (.leaf data_5_30) (.leaf data_5_31)) (.branch [29023, 162836, 168166, 221432, 241556] (.leaf data_5_32) (.leaf data_5_33)))) (.branch [94687, 150548, 168166, 221432, 261888] (.branch [32095, 110228, 168166, 221432, 261888] (.leaf data_5_34) (.branch [61919, 150548, 168166, 231168, 260344] (.leaf data_5_35) (.leaf data_5_36))) (.branch [110228, 135238, 163167, 221432, 261888] (.branch [110228, 131296, 150548, 163167, 261888] (.leaf data_5_37) (.leaf data_5_38)) (.branch [110228, 150548, 168006, 221432, 261888] (.leaf data_5_39) (.leaf data_5_40))))) (.branch [110228, 168166, 222300, 231168, 260096] (.branch [110228, 150772, 231168, 260096, 260447] (.branch [110228, 150548, 221432, 231232, 260096] (.leaf data_5_41) (.branch [110228, 150548, 231168, 260184, 260326] (.leaf data_5_42) (.leaf data_5_43))) (.branch [110228, 163167, 168166, 221432, 259840] (.branch [110228, 154966, 221432, 231168, 260096] (.leaf data_5_44) (.leaf data_5_45)) (.branch [110228, 163167, 221432, 245494, 261888] (.leaf data_5_46) (.leaf data_5_47)))) (.branch [150548, 168166, 221400, 231168, 261780] (.branch [114390, 150548, 221432, 231168, 260096] (.leaf data_5_48) (.branch [130780, 150548, 168166, 221432, 231168] (.leaf data_5_49) (.leaf data_5_50))) (.branch [163167, 168166, 221432, 241556, 260096] (.branch [154710, 221432, 231168, 257684, 260096] (.leaf data_5_51) (.leaf data_5_52)) (.branch [163167, 168166, 221432, 261888, 262111] (.leaf data_5_53) (.leaf data_5_54))))))
  | 6 => .branch [29023, 110228, 150548, 168166, 225528, 231168] (.branch [24824, 29023, 110228, 150548, 168166, 231168, 260096] (.branch [4166, 110228, 150548, 221432, 235334, 260096] (.branch [2047, 29023, 110228, 131296, 150548, 231168] (.branch [256, 29023, 110228, 131296, 150548, 260096] (.leaf data_6_0) (.leaf data_6_1)) (.branch [3092, 29023, 110228, 168166, 221432, 231168, 260096] (.leaf data_6_2) (.branch [4166, 29023, 110228, 150548, 231168, 260344] (.leaf data_6_3) (.leaf data_6_4)))) (.branch [24664, 29023, 150548, 168166, 241556, 260096] (.branch [4166, 110228, 163167, 221432, 231168, 260096] (.leaf data_6_5) (.branch [12374, 110228, 150548, 221432, 231168, 260096] (.leaf data_6_6) (.leaf data_6_7))) (.branch [24664, 110228, 150548, 168166, 235494, 260096] (.leaf data_6_8) (.branch [24664, 110228, 163167, 168166, 231168, 260096] (.leaf data_6_9) (.leaf data_6_10))))) (.branch [29023, 110228, 131296, 150548, 168166, 231168, 260320] (.branch [29023, 40711, 110228, 150548, 168166, 261888] (.branch [28767, 110228, 150548, 168166, 221432, 260096] (.leaf data_6_11) (.branch [29023, 32900, 168166, 224508, 231168, 260096] (.leaf data_6_12) (.leaf data_6_13))) (.branch [29023, 76948, 150548, 168166, 221432, 231168, 260096] (.leaf data_6_14) (.branch [29023, 100096, 110228, 150548, 168166, 221432, 260096] (.leaf data_6_15) (.leaf data_6_16)))) (.branch [29023, 110228, 150548, 164064, 231168, 260096] (.branch [29023, 110228, 131296, 150548, 241556, 260096] (.leaf data_6_17) (.branch [29023, 110228, 134144, 168166, 221432, 231168, 260096] (.leaf data_6_18) (.leaf data_6_19))) (.branch [29023, 110228, 150548, 168166, 221432, 231168, 243712] (.leaf data_6_20) (.branch [29023, 110228, 150548, 168166, 221432, 235494, 261888] (.leaf data_6_21) (.leaf data_6_22)))))) (.branch [29023, 150548, 168166, 231168, 261780, 261884] (.branch [29023, 110228, 171254, 221432, 231168, 260096] (.branch [29023, 110228, 150772, 168166, 221432, 231168, 260096] (.branch [29023, 110228, 150548, 168166, 257788, 261888] (.leaf data_6_23) (.branch [29023, 110228, 150548, 221432, 231392, 260096] (.leaf data_6_24) (.leaf data_6_25))) (.branch [29023, 110228, 163167, 168166, 221432, 261888] (.leaf data_6_26) (.branch [29023, 110228, 168166, 221432, 255992, 261140] (.leaf data_6_27) (.leaf data_6_28)))) (.branch [29023, 135266, 150548, 221432, 231168, 260096] (.branch [29023, 110228, 224508, 231168, 260096, 260326] (.leaf data_6_29) (.branch [29023, 131039, 150548, 168166, 221432, 261888] (.leaf data_6_30) (.leaf data_6_31))) (.branch [29023, 150548, 168166, 221432, 235494, 261780] (.leaf data_6_32) (.branch [29023, 150548, 168166, 221432, 260096, 262036] (.leaf data_6_33) (.leaf data_6_34))))) (.branch [110228, 150548, 168166, 221432, 259935, 261888] (.branch [32095, 110228, 150548, 168166, 221432, 231168, 260096] (.branch [29023, 150548, 221432, 241556, 245494, 260096] (.leaf data_6_35) (.branch [29023, 168166, 221432, 224508, 241556, 260096] (.leaf data_6_36) (.leaf data_6_37))) (.branch [110228, 126684, 150548, 168166, 231168, 260096] (.leaf data_6_38) (.branch [110228, 150548, 154710, 221432, 231168, 260096] (.leaf data_6_39) (.leaf data_6_40)))) (.branch [110228, 168166, 221432, 231168, 260096, 261471] (.branch [110228, 154710, 221432, 231168, 260096] (.leaf data_6_41) (.branch [110228, 163167, 168166, 221432, 241556, 260096] (.leaf data_6_42) (.leaf data_6_43))) (.branch [131039, 150548, 221432, 231168, 245494, 260096] (.leaf data_6_44) (.branch [163167, 168166, 221432, 231168, 257684, 260096] (.leaf data_6_45) (.leaf data_6_46))))))
  | 7 => .branch [29023, 110228, 150548, 168166, 221432, 231168, 255992, 260096] (.branch [29023, 40711, 110228, 150548, 168166, 231168, 260096] (.branch [16404, 29023, 110228, 150548, 168166, 221432, 231168, 260096] (.leaf data_7_0) (.leaf data_7_1)) (.branch [29023, 110228, 131296, 150548, 168166, 231168, 260096] (.leaf data_7_2) (.branch [29023, 110228, 150548, 168166, 187638, 221432, 231168, 260096] (.leaf data_7_3) (.leaf data_7_4)))) (.branch [29023, 110228, 150548, 168166, 231168, 257788, 260096] (.branch [29023, 110228, 150548, 168166, 221432, 231168, 260344] (.leaf data_7_5) (.leaf data_7_6)) (.branch [29023, 110228, 168166, 224508, 231168, 260096] (.leaf data_7_7) (.branch [110228, 150548, 168166, 221432, 231168, 259935, 260096] (.leaf data_7_8) (.leaf data_7_9))))
  | 8 => .leaf data_8_0
  | _ => .leaf []

def states (s : Nat) : List (List Nat) := (searchTree s).entries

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

def listed (s : Nat) (ws : List Nat) : Bool := (searchTree s).contains (sortState ws)

lemma listed_mem {s : Nat} {ws : List Nat} (h : listed s ws = true) : sortState ws ∈ states s :=
  SearchTree.mem_of_contains h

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
private lemma check_data_3_0 : data_3_0.all (blocked 3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_3_1 : data_3_1.all (blocked 3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_0 : data_4_0.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_1 : data_4_1.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_2 : data_4_2.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_3 : data_4_3.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_4 : data_4_4.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_5 : data_4_5.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_6 : data_4_6.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_7 : data_4_7.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_8 : data_4_8.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_9 : data_4_9.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_10 : data_4_10.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_11 : data_4_11.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_12 : data_4_12.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_13 : data_4_13.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_14 : data_4_14.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_15 : data_4_15.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_16 : data_4_16.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_17 : data_4_17.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_0 : data_5_0.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_1 : data_5_1.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_2 : data_5_2.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_3 : data_5_3.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_4 : data_5_4.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_5 : data_5_5.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_6 : data_5_6.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_7 : data_5_7.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_8 : data_5_8.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_9 : data_5_9.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_10 : data_5_10.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_11 : data_5_11.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_12 : data_5_12.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_13 : data_5_13.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_14 : data_5_14.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_15 : data_5_15.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_16 : data_5_16.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_17 : data_5_17.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_18 : data_5_18.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_19 : data_5_19.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_20 : data_5_20.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_21 : data_5_21.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_22 : data_5_22.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_23 : data_5_23.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_24 : data_5_24.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_25 : data_5_25.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_26 : data_5_26.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_27 : data_5_27.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_28 : data_5_28.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_29 : data_5_29.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_30 : data_5_30.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_31 : data_5_31.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_32 : data_5_32.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_33 : data_5_33.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_34 : data_5_34.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_35 : data_5_35.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_36 : data_5_36.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_37 : data_5_37.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_38 : data_5_38.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_39 : data_5_39.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_40 : data_5_40.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_41 : data_5_41.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_42 : data_5_42.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_43 : data_5_43.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_44 : data_5_44.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_45 : data_5_45.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_46 : data_5_46.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_47 : data_5_47.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_48 : data_5_48.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_49 : data_5_49.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_50 : data_5_50.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_51 : data_5_51.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_52 : data_5_52.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_53 : data_5_53.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_54 : data_5_54.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_0 : data_6_0.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_1 : data_6_1.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_2 : data_6_2.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_3 : data_6_3.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_4 : data_6_4.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_5 : data_6_5.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_6 : data_6_6.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_7 : data_6_7.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_8 : data_6_8.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_9 : data_6_9.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_10 : data_6_10.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_11 : data_6_11.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_12 : data_6_12.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_13 : data_6_13.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_14 : data_6_14.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_15 : data_6_15.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_16 : data_6_16.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_17 : data_6_17.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_18 : data_6_18.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_19 : data_6_19.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_20 : data_6_20.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_21 : data_6_21.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_22 : data_6_22.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_23 : data_6_23.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_24 : data_6_24.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_25 : data_6_25.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_26 : data_6_26.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_27 : data_6_27.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_28 : data_6_28.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_29 : data_6_29.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_30 : data_6_30.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_31 : data_6_31.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_32 : data_6_32.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_33 : data_6_33.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_34 : data_6_34.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_35 : data_6_35.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_36 : data_6_36.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_37 : data_6_37.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_38 : data_6_38.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_39 : data_6_39.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_40 : data_6_40.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_41 : data_6_41.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_42 : data_6_42.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_43 : data_6_43.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_44 : data_6_44.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_45 : data_6_45.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_46 : data_6_46.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_0 : data_7_0.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_1 : data_7_1.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_2 : data_7_2.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_3 : data_7_3.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_4 : data_7_4.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_5 : data_7_5.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_6 : data_7_6.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_7 : data_7_7.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_8 : data_7_8.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_9 : data_7_9.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_8_0 : data_8_0.all (blocked 8) = true := by decide +kernel

private lemma checkedStates (s : Nat) (hs : s ≤ 8) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries, check_data_3_0, check_data_3_1]
  · simp [states, searchTree, SearchTree.entries, check_data_4_0, check_data_4_1, check_data_4_2, check_data_4_3, check_data_4_4, check_data_4_5, check_data_4_6, check_data_4_7, check_data_4_8, check_data_4_9, check_data_4_10, check_data_4_11, check_data_4_12, check_data_4_13, check_data_4_14, check_data_4_15, check_data_4_16, check_data_4_17]
  · simp [states, searchTree, SearchTree.entries, check_data_5_0, check_data_5_1, check_data_5_2, check_data_5_3, check_data_5_4, check_data_5_5, check_data_5_6, check_data_5_7, check_data_5_8, check_data_5_9, check_data_5_10, check_data_5_11, check_data_5_12, check_data_5_13, check_data_5_14, check_data_5_15, check_data_5_16, check_data_5_17, check_data_5_18, check_data_5_19, check_data_5_20, check_data_5_21, check_data_5_22, check_data_5_23, check_data_5_24, check_data_5_25, check_data_5_26, check_data_5_27, check_data_5_28, check_data_5_29, check_data_5_30, check_data_5_31, check_data_5_32, check_data_5_33, check_data_5_34, check_data_5_35, check_data_5_36, check_data_5_37, check_data_5_38, check_data_5_39, check_data_5_40, check_data_5_41, check_data_5_42, check_data_5_43, check_data_5_44, check_data_5_45, check_data_5_46, check_data_5_47, check_data_5_48, check_data_5_49, check_data_5_50, check_data_5_51, check_data_5_52, check_data_5_53, check_data_5_54]
  · simp [states, searchTree, SearchTree.entries, check_data_6_0, check_data_6_1, check_data_6_2, check_data_6_3, check_data_6_4, check_data_6_5, check_data_6_6, check_data_6_7, check_data_6_8, check_data_6_9, check_data_6_10, check_data_6_11, check_data_6_12, check_data_6_13, check_data_6_14, check_data_6_15, check_data_6_16, check_data_6_17, check_data_6_18, check_data_6_19, check_data_6_20, check_data_6_21, check_data_6_22, check_data_6_23, check_data_6_24, check_data_6_25, check_data_6_26, check_data_6_27, check_data_6_28, check_data_6_29, check_data_6_30, check_data_6_31, check_data_6_32, check_data_6_33, check_data_6_34, check_data_6_35, check_data_6_36, check_data_6_37, check_data_6_38, check_data_6_39, check_data_6_40, check_data_6_41, check_data_6_42, check_data_6_43, check_data_6_44, check_data_6_45, check_data_6_46]
  · simp [states, searchTree, SearchTree.entries, check_data_7_0, check_data_7_1, check_data_7_2, check_data_7_3, check_data_7_4, check_data_7_5, check_data_7_6, check_data_7_7, check_data_7_8, check_data_7_9]
  · simp [states, searchTree, SearchTree.entries, check_data_8_0]

private lemma impossibleState : ∀ s ≤ 8, ∀ ws ∈ states s, ¬ RunD truthMask goal s ws := by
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
  (List.range 9).all (fun s => rootCheck s (inputSubsets.getD i []))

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

private lemma impossibleRoot {s : Nat} {ws : List Nat} (hs : s ≤ 8)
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

private def rowInput (r : Fin 18) : Fin 7 → Bool :=
  fun i => ([1, 9, 15, 17, 23, 24, 25, 26, 33, 34, 38, 70, 73, 83, 85, 106, 114, 124][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 18,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 18, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 18,
    (317576025158835064932510236661413576704 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (317576025158835064932510236661413576704 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 18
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
      have h21 : truthMask < 2 ^ 18 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 8)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (317576025158835064932510236661413576704 : Nat).testBit (tableIndex x)) : False := by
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
  have hz : C.gates.length ≤ 8 := hs
  exact impossibleRoot (by omega) hsub (Run.perm hp' hrun)


def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 7]⟩,
    ⟨.and, [1, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩,
    ⟨.and, [9, 14]⟩], 15⟩

lemma witness_legal : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    (317576025158835064932510236661413576704 : Nat).testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.L_meta_115219_aux

theorem PEqualNP.Outside.L_meta_115219 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317576025158835064932510236661413576704 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317576025158835064932510236661413576704 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  by_cases hs : 9 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_115219_aux.witness, PEqualNP.Outside.L_meta_115219_aux.witness_legal, Nat.le_trans (by decide) hs,
      PEqualNP.Outside.L_meta_115219_aux.witness_eval⟩
  · obtain ⟨C, hfan, hsize, hrep⟩ := h
    exact False.elim (PEqualNP.Outside.L_meta_115219_aux.rulesOut C hfan (by omega) hrep)
