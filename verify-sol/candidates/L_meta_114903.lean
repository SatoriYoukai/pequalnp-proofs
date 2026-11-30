import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114903_aux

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

def roots : List Nat := [64983, 79545, 138018, 215164, 234560, 255872, 260096]
def target : Nat := 9072
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (17, 8), (15, 8), (15, 6), (14, 13), (1, 8), (7, 13), (3, 5),
  (2, 6), (3, 4), (12, 13), (15, 13), (11, 5), (0, 4), (2, 4),
  (11, 6), (14, 8), (7, 9), (12, 5), (7, 4), (10, 13), (10, 9),
  (17, 9), (16, 13), (1, 5), (12, 9), (14, 6), (10, 8), (10, 6),
  (7, 8), (11, 8), (1, 9), (16, 5), (14, 4), (1, 6), (14, 5),
  (17, 6), (3, 6), (2, 8), (12, 6), (0, 13), (3, 13), (17, 5),
  (0, 9), (10, 5), (2, 5), (10, 4), (11, 13), (16, 6), (1, 4)
]

def data_3_0 : List (List Nat) := [
  [146226, 234560, 260024],
  [146226, 234560, 260025],
  [154486, 251760, 260096],
  [211762, 234560, 260025]]

def data_4_0 : List (List Nat) := [
  [1245, 18516, 234560, 260025],
  [1977, 18516, 138018, 234560],
  [2047, 79545, 195446, 234560, 255872],
  [2047, 154486, 234560, 260025],
  [2118, 18516, 234560, 260898],
  [2118, 154486, 234560, 260096],
  [6242, 13457, 215164, 260096],
  [12304, 138018, 234560, 260024],
  [12304, 138018, 234560, 260025],
  [12336, 138018, 234560, 255872],
  [12848, 138018, 234560, 255872],
  [13457, 198768, 255872, 260096]]

def data_4_1 : List (List Nat) := [
  [13457, 215164, 235360, 260096],
  [13457, 215164, 236642, 260096],
  [13457, 215164, 237408, 260096],
  [13457, 215164, 255901, 260096],
  [13457, 215164, 258016, 260096],
  [13457, 215932, 237410, 260096],
  [13457, 235104, 255872, 260220],
  [13457, 236656, 255872, 260096],
  [13457, 237410, 249724, 260096],
  [13457, 237410, 260220, 262016],
  [13457, 258044, 260096, 262114],
  [13489, 234560, 255872, 260220]]

def data_4_2 : List (List Nat) := [
  [14001, 215164, 234560, 254720],
  [14001, 215164, 234560, 260864],
  [14001, 220030, 260032, 260096],
  [14610, 138018, 234560, 255872],
  [15539, 215164, 234560, 260096],
  [16400, 234560, 260025, 260898],
  [18516, 27583, 260025, 260898],
  [18516, 79545, 234560, 256800],
  [18516, 79545, 234560, 258848],
  [18516, 79545, 234560, 260896],
  [18516, 128953, 234560, 260898],
  [18516, 138018, 234560, 260166]]

def data_4_3 : List (List Nat) := [
  [18516, 152368, 234560, 260096],
  [18516, 195362, 234560, 260025],
  [18516, 210873, 234560, 260898],
  [18516, 234560, 255928, 260898],
  [18516, 234560, 258848, 260025],
  [18516, 234560, 260025, 260896],
  [18516, 234560, 260025, 260898],
  [18516, 234560, 260025, 261986],
  [18516, 234560, 260089, 260898],
  [18516, 234560, 260898, 262073],
  [27583, 154486, 260025, 260096],
  [46289, 78368, 215164, 255872]]

def data_4_4 : List (List Nat) := [
  [52564, 79545, 237410, 260096],
  [56404, 234560, 260025, 260898],
  [56404, 237410, 260025, 260096],
  [60884, 79545, 260096, 262114],
  [62865, 215164, 234560, 258848],
  [62912, 79545, 154486, 260096],
  [63488, 154486, 234560, 260025],
  [64116, 79545, 234560, 255872],
  [64983, 78368, 138018, 196728, 255872],
  [64983, 79545, 138018, 196728, 254720],
  [64983, 138018, 209016, 255872],
  [64983, 196728, 211746, 255872]]

def data_4_5 : List (List Nat) := [
  [64983, 211746, 234616, 255872],
  [64983, 215164, 234713, 255872],
  [64983, 251000, 255872, 260898],
  [64983, 253048, 255872, 260898],
  [77840, 138018, 234560, 260025],
  [77872, 138018, 234560, 255872],
  [77880, 138018, 234560, 259984],
  [77880, 138018, 234560, 259985],
  [77880, 146226, 234560, 255872],
  [78368, 215164, 242897, 255872],
  [78384, 138018, 234560, 255872],
  [79537, 215164, 234560, 254720]]

def data_4_6 : List (List Nat) := [
  [79545, 96884, 234560, 255872],
  [79545, 146226, 234560, 255872],
  [79545, 149620, 234560, 254720],
  [79545, 149620, 234560, 260864],
  [79545, 152368, 234560, 260096],
  [79545, 154486, 235328, 260096],
  [79545, 154486, 251712, 260096],
  [79545, 211762, 234560, 255872],
  [79545, 215156, 234560, 254720],
  [79545, 220022, 260032, 260096],
  [79545, 234560, 255872, 260656],
  [79545, 234560, 255872, 260724]]

def data_4_7 : List (List Nat) := [
  [79545, 253012, 260032, 260898],
  [107657, 234560, 260025, 260096],
  [128953, 154486, 234560, 260096],
  [138018, 253012, 260025, 261184],
  [138018, 253052, 259985, 261184],
  [147379, 215164, 234560, 260864],
  [147379, 215932, 234560, 260096],
  [152368, 154486, 234560, 260096],
  [152368, 215164, 234560, 260096],
  [152368, 234560, 255872, 260096],
  [152368, 234560, 260025, 260096],
  [154418, 234560, 260025, 260096]]

def data_4_8 : List (List Nat) := [
  [154484, 234560, 260025, 260096],
  [154486, 210873, 234560, 260096],
  [154486, 227257, 234560, 260096],
  [154486, 234560, 253952, 260025],
  [154486, 234560, 255928, 260096],
  [154486, 234560, 258048, 260025],
  [154486, 234560, 260016, 260096],
  [154486, 234560, 260025, 260096],
  [154486, 234560, 260025, 261184],
  [154486, 234560, 260089, 260096],
  [154486, 234560, 260096, 262073],
  [154486, 234616, 255872, 260096]]

def data_4_9 : List (List Nat) := [
  [154486, 235120, 255872, 260096],
  [188278, 234560, 260025, 260096],
  [194481, 220030, 234560, 260096],
  [212209, 215164, 255872, 260096],
  [215124, 234560, 260025, 260898],
  [215164, 234560, 260898, 262033],
  [220022, 234560, 260025, 260096],
  [220030, 234560, 260017, 260096],
  [234560, 243627, 260025, 260898],
  [234560, 253012, 260025, 260898],
  [234560, 253814, 260025, 260096],
  [237410, 253012, 260025, 260096]]

def data_4_10 : List (List Nat) := [
  [237410, 253052, 259985, 260096],
  [243449, 253012, 255872, 260898]]

def data_5_0 : List (List Nat) := [
  [1177, 64983, 215164, 234560, 255872],
  [1245, 18516, 79545, 234560, 255872],
  [1245, 64983, 215164, 234560, 260025],
  [1495, 79545, 215164, 237410, 255872],
  [1495, 138018, 215164, 234560, 260025],
  [1721, 18516, 138018, 234560, 255872],
  [1963, 79545, 138018, 234560, 255872],
  [1977, 64983, 138018, 215164, 234560],
  [2047, 13457, 138018, 215164, 260032],
  [2047, 13457, 138018, 234560, 255872, 260220],
  [2047, 13457, 215164, 234560, 255872, 260898],
  [2047, 13457, 215164, 237410, 255872]]

def data_5_1 : List (List Nat) := [
  [2047, 18516, 138018, 234560, 260025],
  [2047, 63572, 79545, 138018, 234560, 255872],
  [2047, 79545, 154486, 234560, 255872],
  [2047, 138018, 215164, 234560, 259985],
  [2071, 79545, 138018, 215164, 260096],
  [2111, 13457, 138018, 215164, 260096],
  [2118, 18516, 138018, 234560, 260096],
  [2118, 64983, 215164, 234560, 260898],
  [2158, 138018, 215164, 234560, 260096],
  [4640, 13457, 215164, 260032, 260096],
  [4640, 13457, 234560, 255872, 260220],
  [4640, 63572, 79545, 234560, 255872]]

def data_5_2 : List (List Nat) := [
  [4640, 79545, 234560, 255872, 260180],
  [4656, 79545, 234560, 255872, 260096],
  [4656, 154486, 234560, 255872, 260096],
  [6178, 13457, 215164, 234560, 260096],
  [6231, 79545, 215164, 234560, 260898],
  [6242, 64983, 79545, 215164, 260096],
  [6271, 13457, 215164, 237410, 260096],
  [6271, 18516, 79545, 234560, 260898],
  [6271, 63572, 79545, 138018, 234560],
  [6271, 64983, 77880, 138018, 234560],
  [6271, 79545, 138018, 234560, 260180],
  [6271, 79545, 154486, 234560, 260096]]

def data_5_3 : List (List Nat) := [
  [12304, 64983, 138018, 234560, 255872],
  [12304, 77880, 138018, 234560, 255872],
  [12304, 79545, 138018, 234560, 255872],
  [13457, 18492, 138018, 255872, 260096],
  [13457, 24733, 215164, 255872, 260096],
  [13457, 46979, 138018, 260032, 260096],
  [13457, 46979, 237410, 255872, 260096],
  [13457, 63488, 215164, 237410, 255872],
  [13457, 65592, 138018, 260032, 260096],
  [13457, 77880, 138018, 234560, 255872],
  [13457, 78368, 215164, 234560, 255872],
  [13457, 124125, 215164, 260032, 260096]]

def data_5_4 : List (List Nat) := [
  [13457, 131840, 215164, 237410, 260096],
  [13457, 133168, 234560, 255872, 260096],
  [13457, 133920, 215164, 234560, 260096],
  [13457, 135968, 215164, 234560, 260096],
  [13457, 138018, 215164, 234560, 260864],
  [13457, 138018, 215164, 235328, 260096],
  [13457, 138018, 215164, 255872, 260160],
  [13457, 138018, 215164, 255936, 260096],
  [13457, 138018, 215164, 260032, 260096],
  [13457, 138018, 215164, 260049, 260096],
  [13457, 138018, 215164, 260096, 262080],
  [13457, 138018, 215932, 234560, 260096]]

def data_5_5 : List (List Nat) := [
  [13457, 138018, 234560, 260025, 260220],
  [13457, 138018, 234560, 260220, 262016],
  [13457, 138018, 243651, 255872, 260096],
  [13457, 138018, 253052, 255872, 261184],
  [13457, 138018, 253052, 260032, 260096],
  [13457, 138018, 255872, 260220, 261184],
  [13457, 138018, 258044, 260032, 260096],
  [13457, 138018, 260032, 260096, 260220],
  [13457, 138018, 260032, 260096, 262140],
  [13457, 171874, 215164, 255872, 260096],
  [13457, 198752, 215164, 255872, 260096],
  [13457, 203618, 215164, 255872, 260096]]

def data_5_6 : List (List Nat) := [
  [13457, 215164, 231168, 237410, 260096],
  [13457, 215164, 234560, 255965, 260096],
  [13457, 215164, 234560, 257952, 260096],
  [13457, 215164, 234560, 260000, 260096],
  [13457, 215164, 234560, 260898, 262016],
  [13457, 215164, 235104, 255872, 260096],
  [13457, 215164, 236640, 255872, 260096],
  [13457, 215164, 237410, 255872, 260096],
  [13457, 215164, 237410, 258044, 260096],
  [13457, 215164, 237410, 259985, 260096],
  [13457, 215164, 237410, 260025, 260096],
  [13457, 215164, 237410, 260032, 260096]]

def data_5_7 : List (List Nat) := [
  [13457, 215164, 237410, 260096, 262016],
  [13457, 215164, 245747, 255872, 260096],
  [13457, 215164, 255872, 260096, 261986],
  [13457, 215164, 255872, 260096, 262114],
  [13457, 215164, 255872, 260898, 261184],
  [13457, 234560, 258044, 260096, 262050],
  [13457, 237410, 253052, 255872, 260096],
  [13457, 237410, 255872, 258044, 260096],
  [13457, 237410, 255872, 260096, 260220],
  [13489, 215164, 234560, 255872, 260096],
  [13521, 138018, 215164, 255872, 260096],
  [14001, 64983, 234560, 255872, 260220]]

def data_5_8 : List (List Nat) := [
  [14001, 131840, 215164, 234560, 260096],
  [14001, 138018, 215164, 260032, 260096],
  [14001, 138018, 234560, 255872, 260220],
  [14001, 215164, 234560, 255872, 260898],
  [14001, 220030, 234560, 255872, 260096],
  [15763, 138018, 215164, 260032, 260096],
  [15763, 138018, 234560, 255872, 260220],
  [15763, 215164, 234560, 255872, 260898],
  [16400, 138018, 234560, 260025, 260096],
  [18516, 27583, 79545, 255872, 260898],
  [18516, 27583, 138018, 243449, 255872, 260096],
  [18516, 27583, 138018, 260025, 260096]]

def data_5_9 : List (List Nat) := [
  [18516, 58752, 79545, 234560, 260898],
  [18516, 58752, 79545, 237410, 260096],
  [18516, 62912, 79545, 138018, 260096],
  [18516, 63488, 138018, 234560, 260025],
  [18516, 64983, 234560, 260025, 260898],
  [18516, 65592, 234560, 255872, 260898],
  [18516, 77880, 138018, 234560, 255872],
  [18516, 78368, 79545, 234560, 255872],
  [18516, 79545, 131840, 234560, 260898],
  [18516, 79545, 133920, 234560, 260096],
  [18516, 79545, 135968, 234560, 260096],
  [18516, 79545, 138018, 234560, 254720]]

def data_5_10 : List (List Nat) := [
  [18516, 79545, 138018, 234560, 260864],
  [18516, 79545, 138018, 235328, 260096],
  [18516, 79545, 195362, 234560, 255872],
  [18516, 79545, 203618, 255872, 260096],
  [18516, 79545, 211746, 234560, 255872],
  [18516, 79545, 234560, 254720, 260898],
  [18516, 79545, 234560, 255872, 260640],
  [18516, 79545, 234560, 255872, 260898],
  [18516, 79545, 234560, 255872, 260982],
  [18516, 79545, 234560, 255872, 261986],
  [18516, 79545, 234560, 258004, 260898],
  [18516, 79545, 234560, 258044, 260898]]

def data_5_11 : List (List Nat) := [
  [18516, 79545, 234560, 260025, 260898],
  [18516, 79545, 234560, 260032, 260898],
  [18516, 79545, 234560, 260898, 262016],
  [18516, 124125, 234560, 260025, 260096],
  [18516, 128953, 138018, 234560, 260096],
  [18516, 135968, 234560, 260025, 260096],
  [18516, 138018, 210873, 234560, 260096],
  [18516, 138018, 234560, 253952, 260025],
  [18516, 138018, 234560, 255872, 260152],
  [18516, 138018, 234560, 255872, 260422],
  [18516, 138018, 234560, 255928, 260096],
  [18516, 138018, 234560, 258048, 260025]]

def data_5_12 : List (List Nat) := [
  [18516, 138018, 234560, 260025, 260096],
  [18516, 138018, 234560, 260025, 260898],
  [18516, 138018, 234560, 260025, 261184],
  [18516, 138018, 234560, 260089, 260096],
  [18516, 138018, 234560, 260096, 262073],
  [18516, 138018, 234616, 255872, 260096],
  [18516, 138018, 237410, 260025, 260096],
  [18516, 154486, 234560, 260025, 260096],
  [18516, 182598, 234560, 255872, 260898],
  [18516, 215164, 234560, 260025, 260898],
  [18516, 234560, 237410, 260025, 260096],
  [18516, 234560, 243449, 255872, 260898]]

def data_5_13 : List (List Nat) := [
  [18516, 234560, 255872, 260025, 260898],
  [18516, 234560, 255872, 260898, 261817],
  [18516, 234560, 260025, 260096, 260898],
  [18516, 234560, 260025, 260898],
  [18772, 79545, 138018, 234560, 260096],
  [22870, 138018, 234560, 260025, 260096],
  [23156, 79545, 234560, 255872, 260096],
  [26684, 64983, 79545, 138018, 255872],
  [27031, 79545, 215164, 255872, 260898],
  [27031, 138018, 215164, 260025, 260096],
  [27583, 63572, 79545, 138018, 255872],
  [27583, 64983, 77880, 138018, 255872]]

def data_5_14 : List (List Nat) := [
  [27583, 64983, 215164, 260025, 260898],
  [27583, 79545, 138018, 255872, 260180],
  [27583, 79545, 154486, 255872, 260096],
  [27583, 138018, 215164, 259985, 260096],
  [30804, 79545, 138018, 234560, 255872],
  [37952, 64983, 79545, 138018, 215164, 254720],
  [37952, 138018, 215164, 259985, 260096],
  [37968, 138018, 215164, 255872, 260096],
  [46289, 79545, 138018, 255872, 260220],
  [46289, 79545, 215164, 255872, 260898],
  [46289, 138018, 253052, 255872, 260096],
  [46289, 215164, 237410, 255872, 260096]]

def data_5_15 : List (List Nat) := [
  [46979, 64983, 234560, 260025, 260898],
  [46979, 138018, 234560, 259985, 260096],
  [56404, 79545, 234560, 255872, 260898],
  [56404, 79545, 237410, 255872, 260096],
  [56404, 138018, 234560, 260025, 260096],
  [58752, 63572, 79545, 138018, 234560],
  [58752, 64983, 77880, 138018, 234560],
  [58752, 79545, 138018, 234560, 260180],
  [58752, 79545, 154486, 234560, 260096],
  [59476, 79545, 138018, 234560, 255872],
  [60884, 79545, 138018, 260032, 260096],
  [60884, 79545, 215164, 234560, 260898]]

def data_5_16 : List (List Nat) := [
  [60884, 79545, 215164, 237410, 260096],
  [60884, 79545, 234560, 260096, 262050],
  [60884, 79545, 237410, 255872, 260096],
  [62865, 64983, 215164, 234560, 260898],
  [62865, 79545, 138018, 234560, 260220],
  [62865, 79545, 215164, 234560, 260898],
  [62865, 79545, 215164, 237410, 260096],
  [62865, 135968, 215164, 234560, 260096],
  [62865, 215164, 234560, 260025, 260898],
  [62929, 79545, 138018, 215164, 260096],
  [63488, 64983, 79545, 138018, 196728, 255872],
  [63488, 79545, 154486, 234560, 255872]]

def data_5_17 : List (List Nat) := [
  [63488, 138018, 215164, 234560, 259985],
  [63504, 79545, 138018, 234560, 255872],
  [63504, 138018, 215164, 234560, 255872],
  [63572, 77880, 138018, 234560, 255872],
  [63572, 79545, 124125, 234560, 255872],
  [63572, 79545, 138018, 196672, 255872],
  [63572, 79545, 138018, 233536, 255872],
  [63572, 79545, 138018, 234560, 255872],
  [63572, 79545, 138018, 234560, 260025],
  [63572, 79545, 138018, 234560, 262016],
  [63572, 79545, 138018, 243449, 255872],
  [63572, 79545, 138018, 255872, 261184]]

def data_5_18 : List (List Nat) := [
  [63572, 79545, 138018, 260032, 260096],
  [63572, 79545, 195446, 234560, 255872],
  [63572, 79545, 234560, 237410, 255872],
  [63572, 79545, 234560, 255872, 260898],
  [63572, 138018, 182598, 234560, 255872],
  [63572, 138018, 234560, 243449, 255872],
  [63830, 79545, 138018, 215164, 234560, 255872],
  [63830, 79545, 138018, 234560, 255872],
  [64596, 79545, 138018, 234560, 255872],
  [64657, 215164, 234560, 255872, 260898],
  [64657, 215164, 237410, 255872, 260096],
  [64915, 215164, 234560, 255872, 260898]]

def data_5_19 : List (List Nat) := [
  [64980, 79545, 138018, 260032, 260096],
  [64983, 65592, 211746, 234560, 255872],
  [64983, 65656, 79545, 138018, 255872, 260096],
  [64983, 73784, 138018, 234560, 255872],
  [64983, 74905, 215164, 260032, 260096],
  [64983, 75448, 138018, 260032, 260096],
  [64983, 77824, 79545, 138018, 196728, 255872],
  [64983, 77824, 112377, 138018, 215164, 255872],
  [64983, 77824, 138018, 196728, 255872],
  [64983, 77824, 138018, 234616, 255872],
  [64983, 77840, 138018, 234560, 255872],
  [64983, 77880, 124125, 234560, 255872]]

def data_5_20 : List (List Nat) := [
  [64983, 77880, 138018, 196672, 255872],
  [64983, 77880, 138018, 233536, 255872],
  [64983, 77880, 138018, 234560, 255872],
  [64983, 77880, 138018, 234560, 260024],
  [64983, 77880, 138018, 234560, 260025],
  [64983, 77880, 138018, 242808, 255872],
  [64983, 77880, 138018, 255872, 261184],
  [64983, 77880, 234560, 237410, 255872],
  [64983, 78368, 138018, 215164, 243449, 255872],
  [64983, 78368, 215164, 243449, 255872],
  [64983, 78392, 138018, 215164, 234560, 255872],
  [64983, 78392, 138018, 234560, 255872]]

def data_5_21 : List (List Nat) := [
  [64983, 78904, 138018, 234560, 255872],
  [64983, 79544, 138018, 260032, 260096],
  [64983, 79545, 122972, 234560, 255872],
  [64983, 79545, 138018, 189184, 215164, 234560],
  [64983, 79545, 138018, 196672, 215164, 254720],
  [64983, 79545, 138018, 196672, 255872, 256124],
  [64983, 79545, 138018, 196728, 241664, 255872],
  [64983, 79545, 138018, 196728, 253952, 255872],
  [64983, 79545, 138018, 196728, 255872, 260096],
  [64983, 79545, 138018, 196728, 255872, 260216],
  [64983, 79545, 138018, 196728, 255872, 260220],
  [64983, 79545, 138018, 196728, 255872, 260898]]

def data_5_22 : List (List Nat) := [
  [64983, 79545, 138018, 196728, 255992, 260096],
  [64983, 79545, 138018, 205568, 215164, 234560],
  [64983, 79545, 138018, 208960, 215164, 255872],
  [64983, 79545, 138018, 215164, 234560, 254720],
  [64983, 79545, 138018, 215164, 241784, 255872],
  [64983, 79545, 138018, 215164, 243449, 254720],
  [64983, 79545, 138018, 223356, 234560, 255872],
  [64983, 79545, 138018, 235459, 255872],
  [64983, 79545, 138018, 241784, 255872],
  [64983, 79545, 138018, 255872, 260156],
  [64983, 79545, 138018, 255872, 260216],
  [64983, 79545, 138018, 260032, 260152]]

def data_5_23 : List (List Nat) := [
  [64983, 79545, 139171, 234560, 255872],
  [64983, 79545, 146210, 215164, 234560, 255872],
  [64983, 79545, 154486, 260032, 260096],
  [64983, 79545, 194676, 234560, 255872],
  [64983, 79545, 215164, 234560, 256800],
  [64983, 79545, 215164, 234560, 258848],
  [64983, 79545, 215164, 234560, 260130],
  [64983, 79545, 215164, 234560, 260896],
  [64983, 79545, 215164, 235360, 260096],
  [64983, 79545, 215164, 236642, 260096],
  [64983, 79545, 215164, 237408, 260096],
  [64983, 79545, 215164, 255901, 260096]]

def data_5_24 : List (List Nat) := [
  [64983, 79545, 215164, 258016, 260096],
  [64983, 79545, 215932, 237410, 260096],
  [64983, 79545, 234560, 255872, 260188],
  [64983, 79545, 234560, 255872, 260212],
  [64983, 79545, 234560, 257952, 260220],
  [64983, 79545, 234560, 260000, 260220],
  [64983, 79545, 234560, 260220, 262048],
  [64983, 79545, 235104, 255872, 260220],
  [64983, 79545, 237410, 249724, 260096],
  [64983, 79545, 237410, 260220, 262016],
  [64983, 79545, 253052, 260032, 260898],
  [64983, 79545, 258044, 260096, 262114]]

def data_5_25 : List (List Nat) := [
  [64983, 79609, 138018, 215164, 255872, 260096],
  [64983, 128953, 215164, 234560, 260898],
  [64983, 138018, 184263, 234560, 255872],
  [64983, 138018, 210681, 255872, 260220],
  [64983, 138018, 211000, 234560, 255872],
  [64983, 138018, 211770, 234560, 255872],
  [64983, 138018, 215164, 234560, 260166],
  [64983, 138018, 215164, 235257, 255872],
  [64983, 138018, 227452, 243449, 255872],
  [64983, 138018, 234560, 241784, 255872],
  [64983, 138018, 234560, 242808, 255872],
  [64983, 138018, 251000, 255872, 260096]]

def data_5_26 : List (List Nat) := [
  [64983, 138018, 253048, 255872, 260096],
  [64983, 138018, 253052, 260025, 261184],
  [64983, 154486, 234560, 260025, 260096],
  [64983, 187238, 215164, 260032, 260096],
  [64983, 195362, 215164, 234560, 260025],
  [64983, 210873, 215164, 234560, 260898],
  [64983, 211746, 215164, 243449, 255872],
  [64983, 213048, 234560, 255872, 260898],
  [64983, 213048, 234560, 260025, 260898],
  [64983, 215096, 234560, 255872, 260898],
  [64983, 215164, 234560, 255872, 260966],
  [64983, 215164, 234560, 255928, 260898]]

def data_5_27 : List (List Nat) := [
  [64983, 215164, 234560, 258848, 260025],
  [64983, 215164, 234560, 259985, 260898],
  [64983, 215164, 234560, 260025, 260896],
  [64983, 215164, 234560, 260025, 260898],
  [64983, 215164, 234560, 260025, 261986],
  [64983, 215164, 234560, 260089, 260898],
  [64983, 215164, 234560, 260898, 262073],
  [64983, 215164, 234616, 255872, 260898],
  [64983, 234560, 253052, 260025, 260898],
  [64983, 237410, 253052, 260025, 260096],
  [64983, 243449, 253052, 255872, 260898],
  [65592, 154486, 234560, 255872, 260096]]

def data_5_28 : List (List Nat) := [
  [77840, 79545, 138018, 234560, 255872],
  [77880, 138018, 196599, 234560, 255872],
  [77880, 138018, 197160, 234560, 255872],
  [77880, 138018, 234560, 255872, 261591],
  [77880, 138018, 234560, 255872, 262103],
  [78993, 138018, 215164, 260032, 260096],
  [78993, 215164, 237410, 255872, 260096],
  [79505, 138018, 215164, 260032, 260096],
  [79537, 215164, 234560, 255872, 260898],
  [79545, 96340, 138018, 234560, 255872],
  [79545, 107657, 234560, 255872, 260096],
  [79545, 124125, 234560, 255872, 260180]]

def data_5_29 : List (List Nat) := [
  [79545, 131840, 149620, 234560, 260096],
  [79545, 131840, 154486, 234560, 260096],
  [79545, 138018, 150356, 234560, 260096],
  [79545, 138018, 194676, 234560, 255872],
  [79545, 138018, 195446, 234560, 255872],
  [79545, 138018, 196672, 255872, 260180],
  [79545, 138018, 196688, 255872, 260096],
  [79545, 138018, 198571, 234560, 255872],
  [79545, 138018, 215124, 260032, 260096],
  [79545, 138018, 215164, 259537, 260096],
  [79545, 138018, 215164, 260049, 260096],
  [79545, 138018, 215164, 260072, 260096]]

def data_5_30 : List (List Nat) := [
  [79545, 138018, 233536, 255872, 260180],
  [79545, 138018, 234560, 255872, 256084],
  [79545, 138018, 234560, 255872, 260112],
  [79545, 138018, 234560, 255872, 260180],
  [79545, 138018, 234560, 255872, 260212],
  [79545, 138018, 234560, 255872, 260438],
  [79545, 138018, 234560, 255872, 260982],
  [79545, 138018, 234560, 255872, 261204],
  [79545, 138018, 234560, 259985, 260220],
  [79545, 138018, 234560, 260025, 260180],
  [79545, 138018, 234560, 260180, 262016],
  [79545, 138018, 234576, 255872, 260096]]

def data_5_31 : List (List Nat) := [
  [79545, 138018, 237410, 255872, 260180],
  [79545, 138018, 253012, 255872, 261184],
  [79545, 138018, 253012, 260032, 260096],
  [79545, 138034, 234560, 255872, 260096],
  [79545, 148224, 154486, 234560, 260096],
  [79545, 149620, 234560, 255872, 260898],
  [79545, 154486, 196672, 255872, 260096],
  [79545, 154486, 215164, 260032, 260096],
  [79545, 154486, 234560, 253952, 255872],
  [79545, 154486, 234560, 255872, 260096],
  [79545, 154486, 234560, 255872, 260180],
  [79545, 154486, 234560, 255872, 260220]]

def data_5_32 : List (List Nat) := [
  [79545, 154486, 234560, 255872, 261184],
  [79545, 154486, 234560, 260025, 260096],
  [79545, 154486, 234560, 260032, 260096],
  [79545, 154486, 234560, 260096, 262016],
  [79545, 188278, 234560, 255872, 260096],
  [79545, 195446, 215164, 234560, 255872],
  [79545, 195446, 234560, 255872, 260096],
  [79545, 195446, 234560, 255872, 260220],
  [79545, 196087, 234560, 255872, 260220],
  [79545, 196599, 215164, 234560, 254720],
  [79545, 196599, 215164, 234560, 260864],
  [79545, 196599, 220030, 260032, 260096]]

def data_5_33 : List (List Nat) := [
  [79545, 215124, 234560, 255872, 260898],
  [79545, 215156, 234560, 255872, 260898],
  [79545, 215164, 234560, 254720, 262135],
  [79545, 215164, 234560, 255872, 260982],
  [79545, 215164, 234560, 255912, 260898],
  [79545, 215164, 234560, 258004, 260898],
  [79545, 215164, 234560, 259985, 260898],
  [79545, 215164, 235112, 255872, 260898],
  [79545, 215164, 237410, 255872, 260648],
  [79545, 215164, 242897, 255872, 260898],
  [79545, 220022, 234560, 255872, 260096],
  [79545, 234560, 237410, 255872, 260180]]

def data_5_34 : List (List Nat) := [
  [79545, 234560, 243627, 255872, 260898],
  [79545, 234560, 253012, 255872, 260898],
  [79545, 234560, 253814, 255872, 260096],
  [79545, 234560, 255872, 260096, 260982],
  [79545, 234560, 255872, 260180, 260898],
  [79545, 234560, 255872, 260180, 260982],
  [79545, 237410, 253012, 255872, 260096],
  [124125, 215164, 234560, 259985, 260096],
  [131840, 147379, 215164, 234560, 260096],
  [138018, 145297, 215164, 234560, 260096],
  [138018, 147379, 215164, 260032, 260096],
  [138018, 149620, 234560, 260025, 260096]]

def data_5_35 : List (List Nat) := [
  [138018, 154486, 234560, 260025, 260096],
  [138018, 182598, 234560, 255872, 260180],
  [138018, 194481, 215164, 234560, 260096],
  [138018, 210129, 215164, 255872, 260096],
  [138018, 215124, 234560, 260025, 260096],
  [138018, 215164, 234560, 255872, 260112],
  [138018, 215164, 234560, 255888, 260096],
  [138018, 215164, 234560, 259985, 260096],
  [138018, 215164, 234560, 259985, 261184],
  [138018, 215164, 234560, 260017, 260096],
  [138018, 215164, 234560, 260025, 260648],
  [138018, 215164, 234560, 260049, 260096]]

def data_5_36 : List (List Nat) := [
  [138018, 215164, 234560, 260096, 262033],
  [138018, 215164, 234576, 255872, 260096],
  [138018, 215164, 235112, 260025, 260096],
  [138018, 215164, 237410, 259985, 260096],
  [138018, 215164, 248686, 260032, 260096],
  [138018, 234560, 243449, 255872, 260180],
  [138018, 234560, 243627, 260025, 260096],
  [138018, 234560, 253012, 260025, 260096],
  [138018, 234560, 253052, 259985, 260096],
  [138018, 242897, 253052, 255872, 260096],
  [138018, 243449, 253012, 255872, 260096],
  [138034, 215164, 234560, 255872, 260096]]

def data_5_37 : List (List Nat) := [
  [146609, 215164, 234560, 255872, 260096],
  [147379, 215164, 242897, 255872, 260096],
  [154486, 182598, 234560, 255872, 260096],
  [154486, 215164, 234560, 260025, 260096],
  [154486, 234560, 243449, 255872, 260096],
  [154486, 234560, 255872, 260025, 260096],
  [154486, 234560, 255872, 260096, 261817],
  [154486, 234560, 260025, 260096],
  [196599, 220030, 234560, 260025, 260096],
  [197160, 215164, 234560, 260025, 260898],
  [215164, 234560, 237410, 259985, 260096],
  [215164, 234560, 255872, 260898, 261265]]

def data_5_38 : List (List Nat) := [
  [215164, 234560, 259985, 260096, 260898],
  [215164, 234560, 260025, 260898, 261591],
  [215164, 234560, 260025, 260898, 262103],
  [215164, 237410, 242897, 255872, 260096],
  [215164, 237410, 248686, 255872, 260096],
  [215164, 237410, 255872, 260096, 261265]]

def data_6_0 : List (List Nat) := [
  [16, 79545, 138018, 234560, 255872, 260096],
  [16, 138018, 215164, 234560, 255872, 260096],
  [64, 64983, 79545, 138018, 215164, 255872, 260096],
  [124, 64983, 79545, 138018, 234560, 255872, 260096],
  [802, 64983, 79545, 215164, 234560, 255872, 260096],
  [1088, 64983, 79545, 138018, 215164, 255872, 260096],
  [1245, 64983, 79545, 215164, 234560, 255872],
  [1495, 79545, 138018, 215164, 234560, 255872],
  [1721, 64983, 138018, 215164, 234560, 255872],
  [1923, 64983, 79545, 138018, 234560, 255872],
  [2047, 13457, 138018, 215164, 234560, 255872],
  [2047, 13457, 138018, 215164, 234560, 255872, 260096]]

def data_6_1 : List (List Nat) := [
  [2047, 18516, 79545, 138018, 234560, 255872],
  [2047, 64983, 79545, 138018, 215164, 260032],
  [2047, 64983, 79545, 138018, 234560, 255872, 260220],
  [2047, 64983, 79545, 215164, 234560, 255872, 260898],
  [2047, 64983, 79545, 215164, 237410, 255872],
  [2047, 64983, 138018, 215164, 234560, 260025],
  [2111, 64983, 79545, 138018, 215164, 260096],
  [2118, 64983, 138018, 215164, 234560, 260096],
  [2172, 64983, 79545, 138018, 234560, 255872, 260096],
  [2850, 64983, 79545, 215164, 234560, 255872, 260096],
  [4160, 64983, 79545, 138018, 215164, 255872, 260096],
  [4640, 13457, 215164, 234560, 255872, 260096]]

def data_6_2 : List (List Nat) := [
  [4640, 18516, 79545, 234560, 255872, 260096],
  [4640, 64983, 79545, 215164, 260032, 260096],
  [4640, 64983, 79545, 234560, 255872, 260220],
  [6178, 64983, 79545, 215164, 234560, 260096],
  [6231, 79545, 138018, 215164, 234560, 260096],
  [6271, 13457, 138018, 215164, 234560, 260096],
  [6271, 18516, 79545, 138018, 234560, 260096],
  [6271, 64983, 79545, 138018, 234560, 260220],
  [6271, 64983, 79545, 215164, 234560, 260898],
  [6271, 64983, 79545, 215164, 237410, 260096],
  [6946, 64983, 79545, 215164, 234560, 255872, 260096],
  [8889, 64983, 138018, 215164, 234560, 255872, 260096]]

def data_6_3 : List (List Nat) := [
  [12288, 64983, 79545, 138018, 215164, 234560, 255872],
  [13457, 27583, 138018, 215164, 255872, 260096],
  [13457, 37952, 138018, 215164, 255872, 260096],
  [13457, 46979, 138018, 234560, 255872, 260096],
  [13457, 63488, 138018, 215164, 234560, 255872],
  [13457, 64983, 138018, 215164, 260032, 260096],
  [13457, 64983, 138018, 234560, 255872, 260220],
  [13457, 64983, 215164, 234560, 255872, 260898],
  [13457, 64983, 215164, 237410, 255872, 260096],
  [13457, 65592, 138018, 234560, 255872, 260096],
  [13457, 79545, 138018, 215164, 260032, 260096],
  [13457, 79545, 138018, 234560, 255872, 260220]]

def data_6_4 : List (List Nat) := [
  [13457, 79545, 215164, 234560, 255872, 260898],
  [13457, 79545, 215164, 237410, 255872, 260096],
  [13457, 124125, 215164, 234560, 255872, 260096],
  [13457, 131840, 138018, 215164, 234560, 260096],
  [13457, 133152, 215164, 234560, 255872, 260096],
  [13457, 138018, 196672, 215164, 255872, 260096],
  [13457, 138018, 215164, 234560, 255872, 260096],
  [13457, 138018, 215164, 234560, 255872, 261184],
  [13457, 138018, 215164, 234560, 258044, 260096],
  [13457, 138018, 215164, 234560, 259985, 260096],
  [13457, 138018, 215164, 234560, 260025, 260096],
  [13457, 138018, 215164, 234560, 260032, 260096]]

def data_6_5 : List (List Nat) := [
  [13457, 138018, 215164, 234560, 260096, 262016],
  [13457, 138018, 215164, 237410, 255872, 260096],
  [13457, 138018, 215164, 242897, 255872, 260096],
  [13457, 138018, 215164, 255872, 260032, 260096],
  [13457, 138018, 215164, 255872, 260096, 261184],
  [13457, 138018, 215164, 260032, 260096],
  [13457, 138018, 234560, 253052, 255872, 260096],
  [13457, 138018, 234560, 255872, 258044, 260096],
  [13457, 138018, 234560, 255872, 260096, 260220],
  [13457, 147379, 215164, 234560, 255872, 260096],
  [13457, 215164, 234560, 237410, 255872, 260096],
  [13457, 215164, 234560, 255872, 260096, 260898]]

def data_6_6 : List (List Nat) := [
  [13457, 215164, 234560, 255872, 260096, 262050],
  [13457, 215164, 237410, 255872, 260096],
  [14001, 64983, 138018, 215164, 234560, 255872, 260096],
  [14001, 64983, 215164, 234560, 255872, 260096],
  [14001, 138018, 215164, 234560, 255872, 260096],
  [15763, 138018, 215164, 234560, 255872, 260096],
  [18492, 64983, 79545, 138018, 255872, 260096],
  [18516, 27583, 79545, 138018, 234560, 255872, 260096],
  [18516, 27583, 79545, 138018, 255872, 260096],
  [18516, 58752, 79545, 138018, 234560, 260096],
  [18516, 63488, 79545, 138018, 234560, 255872],
  [18516, 64983, 79545, 138018, 260032, 260096]]

def data_6_7 : List (List Nat) := [
  [18516, 64983, 79545, 234560, 255872, 260898],
  [18516, 64983, 79545, 237410, 255872, 260096],
  [18516, 64983, 138018, 234560, 260025, 260096],
  [18516, 65592, 138018, 234560, 255872, 260096],
  [18516, 77824, 79545, 138018, 234560, 255872],
  [18516, 79545, 124125, 234560, 255872, 260096],
  [18516, 79545, 131840, 138018, 234560, 260096],
  [18516, 79545, 138018, 196672, 255872, 260096],
  [18516, 79545, 138018, 215164, 260032, 260096],
  [18516, 79545, 138018, 234560, 253952, 255872],
  [18516, 79545, 138018, 234560, 255872, 260096],
  [18516, 79545, 138018, 234560, 255872, 260180]]

def data_6_8 : List (List Nat) := [
  [18516, 79545, 138018, 234560, 255872, 260220],
  [18516, 79545, 138018, 234560, 255872, 260898],
  [18516, 79545, 138018, 234560, 255872, 261184],
  [18516, 79545, 138018, 234560, 258004, 260096],
  [18516, 79545, 138018, 234560, 258044, 260096],
  [18516, 79545, 138018, 234560, 260025, 260096],
  [18516, 79545, 138018, 234560, 260032, 260096],
  [18516, 79545, 138018, 234560, 260096, 262016],
  [18516, 79545, 138018, 237410, 255872, 260096],
  [18516, 79545, 154486, 234560, 255872, 260096],
  [18516, 79545, 215164, 234560, 255872, 260898],
  [18516, 79545, 234560, 237410, 255872, 260096]]

def data_6_9 : List (List Nat) := [
  [18516, 79545, 234560, 255872, 260096, 260898],
  [18516, 79545, 234560, 255872, 260898],
  [18516, 138018, 182598, 234560, 255872, 260096],
  [18516, 138018, 215164, 234560, 260025, 260096],
  [18516, 138018, 234560, 243449, 255872, 260096],
  [18516, 138018, 234560, 255872, 260025, 260096],
  [18516, 138018, 234560, 255872, 260096, 261817],
  [18516, 138018, 234560, 260025, 260096],
  [22870, 79545, 138018, 234560, 255872, 260096],
  [24733, 64983, 79545, 215164, 255872, 260096],
  [25472, 64983, 79545, 138018, 215164, 234560, 260096],
  [26624, 64983, 79545, 138018, 215164, 234560, 255872]]

def data_6_10 : List (List Nat) := [
  [27031, 79545, 138018, 215164, 255872, 260096],
  [27583, 64983, 79545, 138018, 255872, 260220],
  [27583, 64983, 79545, 215164, 255872, 260898],
  [27583, 64983, 138018, 215164, 243449, 255872, 260096],
  [27583, 64983, 138018, 215164, 260025, 260096],
  [37952, 63488, 64983, 79545, 138018, 215164, 255872],
  [37952, 64983, 77824, 79545, 138018, 215164, 255872],
  [37952, 64983, 79545, 138018, 215164, 253952, 255872],
  [37952, 64983, 79545, 138018, 215164, 255872, 260096],
  [37952, 64983, 79545, 138018, 215164, 255872, 260220],
  [37952, 64983, 79545, 138018, 215164, 255872, 260898],
  [37952, 64983, 79545, 138018, 255872, 260220]]

def data_6_11 : List (List Nat) := [
  [37952, 64983, 79545, 215164, 255872, 260898],
  [37952, 64983, 138018, 215164, 260025, 260096],
  [42880, 64983, 79545, 138018, 215164, 234560, 260096],
  [45056, 64983, 79545, 138018, 215164, 234560, 255872],
  [46289, 64983, 79545, 138018, 215164, 255872, 260096],
  [46289, 79545, 138018, 215164, 255872, 260096],
  [46289, 138018, 215164, 234560, 255872, 260096],
  [46979, 64983, 79545, 138018, 260032, 260096],
  [46979, 64983, 79545, 234560, 255872, 260898],
  [46979, 64983, 79545, 237410, 255872, 260096],
  [46979, 64983, 138018, 234560, 260025, 260096],
  [56404, 79545, 138018, 234560, 255872, 260096]]

def data_6_12 : List (List Nat) := [
  [57344, 64983, 79545, 138018, 215164, 234560, 255872],
  [58752, 64983, 79545, 138018, 234560, 260220],
  [58752, 64983, 79545, 215164, 234560, 260898],
  [58752, 64983, 79545, 215164, 237410, 260096],
  [60884, 79545, 138018, 215164, 234560, 255872, 260096],
  [60884, 79545, 138018, 215164, 234560, 260096],
  [60884, 79545, 138018, 234560, 255872, 260096],
  [62865, 64983, 138018, 215164, 234560, 260096],
  [62865, 79545, 138018, 215164, 234560, 260096],
  [62865, 138018, 215164, 234560, 255872, 260096],
  [62865, 138018, 215164, 234560, 260025, 260096],
  [62912, 64983, 79545, 138018, 215164, 260096]]

def data_6_13 : List (List Nat) := [
  [63488, 64983, 79545, 138018, 196672, 215164, 255872],
  [63488, 64983, 79545, 138018, 215164, 234560, 255872],
  [63488, 64983, 79545, 138018, 215164, 243449, 255872],
  [63488, 64983, 79545, 138018, 215164, 260032],
  [63488, 64983, 79545, 215164, 237410, 255872],
  [63488, 64983, 138018, 215164, 234560, 260025],
  [63572, 64983, 79545, 138018, 215164, 234560, 255872],
  [63572, 64983, 79545, 138018, 234560, 255872],
  [63572, 79545, 138018, 215164, 234560, 255872],
  [63572, 79545, 138018, 234560, 255872],
  [63572, 79545, 138018, 234560, 255872, 260096],
  [63572, 79545, 138018, 234560, 255872, 260220]]

def data_6_14 : List (List Nat) := [
  [63746, 64983, 79545, 138018, 215164, 234560, 255872],
  [64657, 138018, 215164, 234560, 255872, 260096],
  [64983, 65592, 77824, 138018, 234560, 255872],
  [64983, 65592, 79545, 138018, 196672, 255872, 260096],
  [64983, 65592, 79545, 138018, 260032, 260096],
  [64983, 65592, 215164, 234560, 255872, 260898],
  [64983, 73728, 79545, 138018, 215164, 234560, 255872],
  [64983, 74905, 215164, 234560, 255872, 260096],
  [64983, 75448, 138018, 215164, 234560, 255872, 260096],
  [64983, 75448, 138018, 234560, 255872, 260096],
  [64983, 77824, 79545, 138018, 196672, 215164, 255872],
  [64983, 77824, 79545, 138018, 215164, 234560, 255872]]

def data_6_15 : List (List Nat) := [
  [64983, 77824, 79545, 138018, 215164, 242752, 255872],
  [64983, 77824, 79545, 138018, 215164, 243449, 255872],
  [64983, 77824, 138018, 215164, 243449, 255872],
  [64983, 77880, 79545, 138018, 215164, 234560, 255872],
  [64983, 77880, 79545, 138018, 234560, 255872],
  [64983, 77880, 138018, 215164, 234560, 255872],
  [64983, 77880, 138018, 234560, 255872],
  [64983, 77880, 138018, 234560, 255872, 260096],
  [64983, 77880, 138018, 234560, 255872, 260220],
  [64983, 78368, 79545, 138018, 215164, 234560, 255872],
  [64983, 78368, 79545, 215164, 234560, 255872],
  [64983, 79545, 82012, 234560, 255872, 260096]]

def data_6_16 : List (List Nat) := [
  [64983, 79545, 84092, 138018, 234560, 255872, 260096],
  [64983, 79545, 99392, 138018, 215164, 255872, 260096],
  [64983, 79545, 103488, 138018, 215164, 255872, 260096],
  [64983, 79545, 112377, 138018, 215164, 255872, 260096],
  [64983, 79545, 122880, 138018, 215164, 234560, 255872],
  [64983, 79545, 124125, 215164, 260032, 260096],
  [64983, 79545, 124125, 234560, 255872, 260220],
  [64983, 79545, 124800, 138018, 215164, 234560, 260096],
  [64983, 79545, 129024, 138018, 215164, 234560, 255872],
  [64983, 79545, 131840, 138018, 215164, 234560, 253952],
  [64983, 79545, 131840, 215164, 234560, 260898],
  [64983, 79545, 131840, 215164, 237410, 260096]]

def data_6_17 : List (List Nat) := [
  [64983, 79545, 133152, 234560, 255872, 260220],
  [64983, 79545, 133920, 215164, 234560, 255872, 260096],
  [64983, 79545, 133920, 215164, 234560, 260096],
  [64983, 79545, 135968, 215164, 234560, 255872, 260096],
  [64983, 79545, 135968, 215164, 234560, 260096],
  [64983, 79545, 137248, 234560, 255872, 260220],
  [64983, 79545, 138018, 149620, 234560, 255872, 260096],
  [64983, 79545, 138018, 163904, 215164, 255872, 260096],
  [64983, 79545, 138018, 169024, 215164, 255872, 260096],
  [64983, 79545, 138018, 190336, 215164, 234560, 260096],
  [64983, 79545, 138018, 194560, 215164, 234560, 255872],
  [64983, 79545, 138018, 195362, 215164, 234560, 255872]]

def data_6_18 : List (List Nat) := [
  [64983, 79545, 138018, 196672, 215164, 253952, 255872],
  [64983, 79545, 138018, 196672, 215164, 255872, 260096],
  [64983, 79545, 138018, 196672, 215164, 255872, 260160],
  [64983, 79545, 138018, 196672, 215164, 255872, 260220],
  [64983, 79545, 138018, 196672, 215164, 255872, 260898],
  [64983, 79545, 138018, 196672, 215164, 255936, 260096],
  [64983, 79545, 138018, 196672, 255872, 260220],
  [64983, 79545, 138018, 196728, 215164, 255872, 260096],
  [64983, 79545, 138018, 196728, 234560, 255872, 260096],
  [64983, 79545, 138018, 196728, 243449, 255872, 260096],
  [64983, 79545, 138018, 196728, 255872, 260096],
  [64983, 79545, 138018, 200768, 215164, 255872, 260096]]

def data_6_19 : List (List Nat) := [
  [64983, 79545, 138018, 201792, 215164, 255872, 260096],
  [64983, 79545, 138018, 206720, 215164, 234560, 260096],
  [64983, 79545, 138018, 210681, 215164, 255872, 260096],
  [64983, 79545, 138018, 210944, 215164, 234560, 255872],
  [64983, 79545, 138018, 211746, 215164, 234560, 255872],
  [64983, 79545, 138018, 215164, 227328, 234560, 255872],
  [64983, 79545, 138018, 215164, 227452, 234560, 255872],
  [64983, 79545, 138018, 215164, 230464, 255872, 260096],
  [64983, 79545, 138018, 215164, 233536, 255872, 260096],
  [64983, 79545, 138018, 215164, 233536, 255872, 260220],
  [64983, 79545, 138018, 215164, 234560, 241664, 255872],
  [64983, 79545, 138018, 215164, 234560, 253952, 255872]]

def data_6_20 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 254720],
  [64983, 79545, 138018, 215164, 234560, 254720, 255872],
  [64983, 79545, 138018, 215164, 234560, 254720, 260096],
  [64983, 79545, 138018, 215164, 234560, 254720, 260898],
  [64983, 79545, 138018, 215164, 234560, 255872, 256000],
  [64983, 79545, 138018, 215164, 234560, 255872, 256124],
  [64983, 79545, 138018, 215164, 234560, 255872, 258048],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 255872, 260128],
  [64983, 79545, 138018, 215164, 234560, 255872, 260152],
  [64983, 79545, 138018, 215164, 234560, 255872, 260160],
  [64983, 79545, 138018, 215164, 234560, 255872, 260180]]

def data_6_21 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 255872, 260220],
  [64983, 79545, 138018, 215164, 234560, 255872, 260223],
  [64983, 79545, 138018, 215164, 234560, 255872, 260354],
  [64983, 79545, 138018, 215164, 234560, 255872, 260422],
  [64983, 79545, 138018, 215164, 234560, 255872, 260640],
  [64983, 79545, 138018, 215164, 234560, 255872, 260648],
  [64983, 79545, 138018, 215164, 234560, 255872, 260864],
  [64983, 79545, 138018, 215164, 234560, 255872, 260898],
  [64983, 79545, 138018, 215164, 234560, 255872, 260990],
  [64983, 79545, 138018, 215164, 234560, 255912, 260096],
  [64983, 79545, 138018, 215164, 234560, 255928, 260096],
  [64983, 79545, 138018, 215164, 234560, 255936, 260096]]

def data_6_22 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 255965, 260096],
  [64983, 79545, 138018, 215164, 234560, 260864],
  [64983, 79545, 138018, 215164, 234616, 255872, 260096],
  [64983, 79545, 138018, 215164, 235104, 255872, 260096],
  [64983, 79545, 138018, 215164, 235112, 255872, 260096],
  [64983, 79545, 138018, 215164, 235328, 255872, 260096],
  [64983, 79545, 138018, 215164, 235328, 260096],
  [64983, 79545, 138018, 215164, 241664, 243449, 255872],
  [64983, 79545, 138018, 215164, 242752, 255872, 260096],
  [64983, 79545, 138018, 215164, 242897, 255872, 260096],
  [64983, 79545, 138018, 215164, 243392, 255872, 260096],
  [64983, 79545, 138018, 215164, 243449, 253952, 255872]]

def data_6_23 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 243449, 255872, 260096],
  [64983, 79545, 138018, 215164, 243449, 255872, 260220],
  [64983, 79545, 138018, 215164, 243449, 255872, 260898],
  [64983, 79545, 138018, 215164, 243651, 255872, 260096],
  [64983, 79545, 138018, 215164, 253952, 260032],
  [64983, 79545, 138018, 215164, 255872, 260160],
  [64983, 79545, 138018, 215164, 255936, 260096],
  [64983, 79545, 138018, 215164, 258048, 260032],
  [64983, 79545, 138018, 215164, 259520, 260096],
  [64983, 79545, 138018, 215164, 260032, 260096],
  [64983, 79545, 138018, 215164, 260032, 260898],
  [64983, 79545, 138018, 215164, 260089, 260096]]

def data_6_24 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 260096, 262080],
  [64983, 79545, 138018, 215676, 234560, 255872, 260096],
  [64983, 79545, 138018, 215932, 234560, 255872, 260096],
  [64983, 79545, 138018, 215932, 234560, 260096],
  [64983, 79545, 138018, 220030, 260032, 260096],
  [64983, 79545, 138018, 227452, 234560, 255872],
  [64983, 79545, 138018, 233536, 255872, 260220],
  [64983, 79545, 138018, 234560, 255872, 256124],
  [64983, 79545, 138018, 234560, 255872, 260152],
  [64983, 79545, 138018, 234560, 255872, 260180],
  [64983, 79545, 138018, 234560, 255872, 260220],
  [64983, 79545, 138018, 234560, 255872, 260990]]

def data_6_25 : List (List Nat) := [
  [64983, 79545, 138018, 234560, 255872, 261244],
  [64983, 79545, 138018, 234560, 260025, 260220],
  [64983, 79545, 138018, 234560, 260220, 262016],
  [64983, 79545, 138018, 234616, 255872, 260096],
  [64983, 79545, 138018, 237410, 255872, 260220],
  [64983, 79545, 138018, 243449, 255872, 260220],
  [64983, 79545, 138018, 243651, 255872, 260096],
  [64983, 79545, 138018, 253052, 255872, 261184],
  [64983, 79545, 138018, 253052, 260032, 260096],
  [64983, 79545, 138018, 255872, 260032, 260220],
  [64983, 79545, 138018, 255872, 260220, 261184],
  [64983, 79545, 138018, 258044, 260032, 260096]]

def data_6_26 : List (List Nat) := [
  [64983, 79545, 138018, 260032, 260096, 260220],
  [64983, 79545, 138018, 260032, 260096, 262140],
  [64983, 79545, 149620, 234560, 255872, 260096],
  [64983, 79545, 154486, 234560, 255872, 260096],
  [64983, 79545, 171874, 215164, 255872, 260096],
  [64983, 79545, 180131, 234560, 255872, 260096],
  [64983, 79545, 195362, 215164, 234560, 255872],
  [64983, 79545, 196599, 234560, 255872, 260220],
  [64983, 79545, 198752, 215164, 255872, 260096],
  [64983, 79545, 203618, 215164, 255872, 260096],
  [64983, 79545, 211746, 215164, 234560, 255872],
  [64983, 79545, 215164, 231168, 237410, 260096]]

def data_6_27 : List (List Nat) := [
  [64983, 79545, 215164, 234560, 254720, 260898],
  [64983, 79545, 215164, 234560, 255872, 260128],
  [64983, 79545, 215164, 234560, 255872, 260640],
  [64983, 79545, 215164, 234560, 255872, 260898],
  [64983, 79545, 215164, 234560, 255872, 261986],
  [64983, 79545, 215164, 234560, 255965, 260096],
  [64983, 79545, 215164, 234560, 257952, 260096],
  [64983, 79545, 215164, 234560, 258044, 260898],
  [64983, 79545, 215164, 234560, 260000, 260096],
  [64983, 79545, 215164, 234560, 260025, 260898],
  [64983, 79545, 215164, 234560, 260032, 260898],
  [64983, 79545, 215164, 234560, 260898, 262016]]

def data_6_28 : List (List Nat) := [
  [64983, 79545, 215164, 235104, 255872, 260096],
  [64983, 79545, 215164, 236640, 255872, 260096],
  [64983, 79545, 215164, 237410, 255872, 260096],
  [64983, 79545, 215164, 237410, 258044, 260096],
  [64983, 79545, 215164, 237410, 260025, 260096],
  [64983, 79545, 215164, 237410, 260032, 260096],
  [64983, 79545, 215164, 237410, 260096, 262016],
  [64983, 79545, 215164, 243449, 255872, 260898],
  [64983, 79545, 215164, 255872, 260096, 261986],
  [64983, 79545, 215164, 255872, 260096, 262114],
  [64983, 79545, 215164, 255872, 260898, 261184],
  [64983, 79545, 234560, 237410, 255872, 260220]]

def data_6_29 : List (List Nat) := [
  [64983, 79545, 234560, 253052, 255872, 260898],
  [64983, 79545, 234560, 255872, 260220, 260898],
  [64983, 79545, 234560, 255872, 260220, 262050],
  [64983, 79545, 234560, 258044, 260096, 262050],
  [64983, 79545, 237410, 253052, 255872, 260096],
  [64983, 79545, 237410, 255872, 258044, 260096],
  [64983, 79545, 237410, 255872, 260096, 260220],
  [64983, 124125, 215164, 234560, 260025, 260096],
  [64983, 128953, 138018, 215164, 234560, 260096],
  [64983, 135968, 215164, 234560, 260025, 260096],
  [64983, 138018, 182598, 215164, 260032, 260096],
  [64983, 138018, 182598, 234560, 255872, 260220]]

def data_6_30 : List (List Nat) := [
  [64983, 138018, 210681, 215164, 255872, 260096],
  [64983, 138018, 210873, 215164, 234560, 260096],
  [64983, 138018, 212923, 215164, 260032, 260096],
  [64983, 138018, 212923, 234560, 255872, 260220],
  [64983, 138018, 213048, 234560, 255872, 260096],
  [64983, 138018, 213048, 234560, 260025, 260096],
  [64983, 138018, 215096, 234560, 255872, 260096],
  [64983, 138018, 215164, 234560, 253952, 260025],
  [64983, 138018, 215164, 234560, 255872, 260152],
  [64983, 138018, 215164, 234560, 255872, 260422],
  [64983, 138018, 215164, 234560, 255928, 260096],
  [64983, 138018, 215164, 234560, 258048, 260025]]

def data_6_31 : List (List Nat) := [
  [64983, 138018, 215164, 234560, 259985, 260096],
  [64983, 138018, 215164, 234560, 260025, 260096],
  [64983, 138018, 215164, 234560, 260025, 260898],
  [64983, 138018, 215164, 234560, 260025, 261184],
  [64983, 138018, 215164, 234560, 260089, 260096],
  [64983, 138018, 215164, 234560, 260096, 262073],
  [64983, 138018, 215164, 234616, 255872, 260096],
  [64983, 138018, 215164, 237410, 260025, 260096],
  [64983, 138018, 220030, 234560, 260025, 260096],
  [64983, 138018, 234560, 243449, 255872, 260220],
  [64983, 138018, 234560, 253052, 260025, 260096],
  [64983, 138018, 243449, 253052, 255872, 260096]]

def data_6_32 : List (List Nat) := [
  [64983, 182598, 215164, 234560, 255872, 260898],
  [64983, 182598, 215164, 237410, 255872, 260096],
  [64983, 187238, 215164, 234560, 255872, 260096],
  [64983, 212923, 215164, 234560, 255872, 260898],
  [64983, 215164, 234560, 237410, 260025, 260096],
  [64983, 215164, 234560, 243449, 255872, 260898],
  [64983, 215164, 234560, 255872, 260025, 260898],
  [64983, 215164, 234560, 255872, 260898, 261817],
  [64983, 215164, 234560, 255872, 260898, 262075],
  [64983, 215164, 234560, 260025, 260096, 260898],
  [64983, 215164, 234560, 260025, 260898],
  [64983, 215164, 237410, 243449, 255872, 260096]]

def data_6_33 : List (List Nat) := [
  [64983, 215164, 237410, 255872, 260096, 261817],
  [65495, 79545, 138018, 215164, 234560, 255872, 260096],
  [65527, 79545, 138018, 215164, 234560, 255872, 260096],
  [78993, 138018, 215164, 234560, 255872, 260096],
  [79505, 138018, 215164, 234560, 255872, 260096],
  [79545, 131840, 196599, 215164, 234560, 260096],
  [79545, 138018, 149620, 234560, 255872, 260096],
  [79545, 138018, 154486, 234560, 255872, 260096],
  [79545, 138018, 196599, 215164, 260032, 260096],
  [79545, 138018, 196599, 234560, 255872, 260220],
  [79545, 138018, 197160, 215164, 260032, 260096],
  [79545, 138018, 197160, 234560, 255872, 260220]]

def data_6_34 : List (List Nat) := [
  [79545, 138018, 215124, 234560, 255872, 260096],
  [79545, 138018, 215164, 234560, 255872, 260180],
  [79545, 138018, 215164, 234560, 255872, 260648],
  [79545, 138018, 215164, 234560, 255912, 260096],
  [79545, 138018, 215164, 234560, 258004, 260096],
  [79545, 138018, 215164, 234560, 259985, 260096],
  [79545, 138018, 215164, 235112, 255872, 260096],
  [79545, 138018, 215164, 242897, 255872, 260096],
  [79545, 138018, 215164, 260032, 260096, 261591],
  [79545, 138018, 215164, 260032, 260096, 262103],
  [79545, 138018, 234560, 243627, 255872, 260096],
  [79545, 138018, 234560, 253012, 255872, 260096]]

def data_6_35 : List (List Nat) := [
  [79545, 138018, 234560, 255872, 258004, 260096],
  [79545, 138018, 234560, 255872, 260096, 260180],
  [79545, 138018, 234560, 255872, 260180],
  [79545, 138018, 234560, 255872, 260220, 261591],
  [79545, 138018, 234560, 255872, 260220, 262103],
  [79545, 154486, 215164, 234560, 255872, 260096],
  [79545, 154486, 234560, 255872, 260096],
  [79545, 196087, 215164, 234560, 255872, 260096],
  [79545, 196599, 215164, 234560, 255872, 260898],
  [79545, 196599, 220030, 234560, 255872, 260096],
  [79545, 197160, 215164, 234560, 255872, 260898],
  [79545, 197160, 215164, 237410, 255872, 260096]]

def data_6_36 : List (List Nat) := [
  [79545, 215164, 234560, 255872, 260898, 261591],
  [79545, 215164, 234560, 255872, 260898, 262103],
  [79545, 215164, 234560, 255872, 260898, 262135],
  [79545, 215164, 237410, 255872, 260096, 261591],
  [138018, 147379, 215164, 234560, 255872, 260096],
  [138018, 196599, 215164, 234560, 260025, 260096],
  [138018, 197160, 215164, 234560, 260025, 260096],
  [138018, 215164, 234560, 242897, 255872, 260096],
  [138018, 215164, 234560, 248686, 255872, 260096],
  [138018, 215164, 234560, 255872, 259985, 260096],
  [138018, 215164, 234560, 255872, 260096, 261265],
  [138018, 215164, 234560, 259985, 260096]]

def data_6_37 : List (List Nat) := [
  [138018, 215164, 234560, 260025, 260096, 261591],
  [138018, 215164, 234560, 260025, 260096, 262103]]

def data_7_0 : List (List Nat) := [
  [2047, 64983, 79545, 138018, 215164, 234560, 255872],
  [2047, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [4640, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [4640, 64983, 79545, 215164, 234560, 255872, 260096],
  [6271, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [6271, 64983, 79545, 138018, 215164, 234560, 260096],
  [6402, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [13457, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [13457, 64983, 138018, 215164, 234560, 255872, 260096],
  [13457, 79545, 138018, 215164, 234560, 255872, 260096],
  [13457, 138018, 215164, 234560, 255872, 260096],
  [18516, 64983, 79545, 138018, 215164, 234560, 255872, 260096]]

def data_7_1 : List (List Nat) := [
  [18516, 64983, 79545, 138018, 234560, 255872, 260096],
  [18516, 79545, 138018, 215164, 234560, 255872, 260096],
  [18516, 79545, 138018, 234560, 255872, 260096],
  [27583, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [27583, 64983, 79545, 138018, 215164, 255872, 260096],
  [37952, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [37952, 64983, 79545, 138018, 215164, 255872, 260096],
  [46979, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [46979, 64983, 79545, 138018, 234560, 255872, 260096],
  [58752, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [58752, 64983, 79545, 138018, 215164, 234560, 260096],
  [63488, 64983, 79545, 138018, 215164, 234560, 255872]]

def data_7_2 : List (List Nat) := [
  [63488, 64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 65592, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 65592, 79545, 138018, 234560, 255872, 260096],
  [64983, 65592, 138018, 215164, 234560, 255872, 260096],
  [64983, 70656, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 75392, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 77824, 79545, 138018, 215164, 234560, 255872],
  [64983, 77824, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 124125, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 124125, 215164, 234560, 255872, 260096],
  [64983, 79545, 131071, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 131840, 138018, 215164, 234560, 255872, 260096]]

def data_7_3 : List (List Nat) := [
  [64983, 79545, 131840, 138018, 215164, 234560, 260096],
  [64983, 79545, 133152, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 133152, 215164, 234560, 255872, 260096],
  [64983, 79545, 135168, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 137216, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 182598, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 196599, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 196672, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 196672, 215164, 255872, 260096],
  [64983, 79545, 138018, 197160, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 212923, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 212992, 215164, 234560, 255872, 260096]]

def data_7_4 : List (List Nat) := [
  [64983, 79545, 138018, 215040, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 220030, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 229117, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 230400, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 233472, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 237410, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 243449, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 253052, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 253952, 255872],
  [64983, 79545, 138018, 215164, 234560, 253952, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 255872, 258044, 260096],
  [64983, 79545, 138018, 215164, 234560, 255872, 260025, 260096]]

def data_7_5 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 255872, 260032, 260096],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 260220],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 260898],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 261184],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 261591],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 261631],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 261817],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 262016],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 262050],
  [64983, 79545, 138018, 215164, 234560, 255872, 260096, 262103],
  [64983, 79545, 138018, 215164, 234560, 255872, 260220]]

def data_7_6 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 255872, 260898],
  [64983, 79545, 138018, 215164, 234560, 255872, 261184],
  [64983, 79545, 138018, 215164, 234560, 258044, 260096],
  [64983, 79545, 138018, 215164, 234560, 260025, 260096],
  [64983, 79545, 138018, 215164, 234560, 260032, 260096],
  [64983, 79545, 138018, 215164, 234560, 260096, 262016],
  [64983, 79545, 138018, 215164, 237410, 255872, 260096],
  [64983, 79545, 138018, 215164, 243449, 255872, 260096],
  [64983, 79545, 138018, 215164, 255872, 260032, 260096],
  [64983, 79545, 138018, 215164, 255872, 260096, 261184],
  [64983, 79545, 138018, 215164, 260032, 260096],
  [64983, 79545, 138018, 220030, 234560, 255872, 260096]]

def data_7_7 : List (List Nat) := [
  [64983, 79545, 138018, 234560, 253052, 255872, 260096],
  [64983, 79545, 138018, 234560, 255872, 258044, 260096],
  [64983, 79545, 138018, 234560, 255872, 260096, 260220],
  [64983, 79545, 138018, 234560, 255872, 260220],
  [64983, 79545, 196599, 215164, 234560, 255872, 260096],
  [64983, 79545, 215164, 234560, 237410, 255872, 260096],
  [64983, 79545, 215164, 234560, 255872, 260096, 260898],
  [64983, 79545, 215164, 234560, 255872, 260096, 262050],
  [64983, 79545, 215164, 234560, 255872, 260898],
  [64983, 79545, 215164, 237410, 255872, 260096],
  [64983, 138018, 182598, 215164, 234560, 255872, 260096],
  [64983, 138018, 212923, 215164, 234560, 255872, 260096]]

def data_7_8 : List (List Nat) := [
  [64983, 138018, 215164, 234560, 243449, 255872, 260096],
  [64983, 138018, 215164, 234560, 255872, 260025, 260096],
  [64983, 138018, 215164, 234560, 255872, 260096, 261817],
  [64983, 138018, 215164, 234560, 260025, 260096],
  [79545, 138018, 196599, 215164, 234560, 255872, 260096],
  [79545, 138018, 197160, 215164, 234560, 255872, 260096],
  [79545, 138018, 215164, 234560, 255872, 260096, 261591],
  [79545, 138018, 215164, 234560, 255872, 260096, 262103]]

def data_8_0 : List (List Nat) := [
  [64983, 79545, 138018, 215164, 234560, 255872, 260096]]

def states : Nat → List (List Nat)
  | 3 => data_3_0
  | 4 => data_4_0 ++ data_4_1 ++ data_4_2 ++ data_4_3 ++ data_4_4 ++ data_4_5 ++ data_4_6 ++ data_4_7 ++ data_4_8 ++ data_4_9 ++ data_4_10
  | 5 => data_5_0 ++ data_5_1 ++ data_5_2 ++ data_5_3 ++ data_5_4 ++ data_5_5 ++ data_5_6 ++ data_5_7 ++ data_5_8 ++ data_5_9 ++ data_5_10 ++ data_5_11 ++ data_5_12 ++ data_5_13 ++ data_5_14 ++ data_5_15 ++ data_5_16 ++ data_5_17 ++ data_5_18 ++ data_5_19 ++ data_5_20 ++ data_5_21 ++ data_5_22 ++ data_5_23 ++ data_5_24 ++ data_5_25 ++ data_5_26 ++ data_5_27 ++ data_5_28 ++ data_5_29 ++ data_5_30 ++ data_5_31 ++ data_5_32 ++ data_5_33 ++ data_5_34 ++ data_5_35 ++ data_5_36 ++ data_5_37 ++ data_5_38
  | 6 => data_6_0 ++ data_6_1 ++ data_6_2 ++ data_6_3 ++ data_6_4 ++ data_6_5 ++ data_6_6 ++ data_6_7 ++ data_6_8 ++ data_6_9 ++ data_6_10 ++ data_6_11 ++ data_6_12 ++ data_6_13 ++ data_6_14 ++ data_6_15 ++ data_6_16 ++ data_6_17 ++ data_6_18 ++ data_6_19 ++ data_6_20 ++ data_6_21 ++ data_6_22 ++ data_6_23 ++ data_6_24 ++ data_6_25 ++ data_6_26 ++ data_6_27 ++ data_6_28 ++ data_6_29 ++ data_6_30 ++ data_6_31 ++ data_6_32 ++ data_6_33 ++ data_6_34 ++ data_6_35 ++ data_6_36 ++ data_6_37
  | 7 => data_7_0 ++ data_7_1 ++ data_7_2 ++ data_7_3 ++ data_7_4 ++ data_7_5 ++ data_7_6 ++ data_7_7 ++ data_7_8
  | 8 => data_8_0
  | _ => []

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

def listed (s : Nat) (ws : List Nat) : Bool := (states s).contains (sortState ws)

lemma listed_mem {s : Nat} {ws : List Nat} (h : listed s ws = true) : sortState ws ∈ states s :=
  List.contains_iff_mem.1 h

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
private lemma check_data_8_0 : data_8_0.all (blocked 8) = true := by decide +kernel

private lemma checkedStates (s : Nat) (hs : s ≤ 8) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · simp [states]
  · simp [states]
  · simp [states]
  · simp [states, check_data_3_0]
  · simp [states, check_data_4_0, check_data_4_1, check_data_4_2, check_data_4_3, check_data_4_4, check_data_4_5, check_data_4_6, check_data_4_7, check_data_4_8, check_data_4_9, check_data_4_10]
  · simp [states, check_data_5_0, check_data_5_1, check_data_5_2, check_data_5_3, check_data_5_4, check_data_5_5, check_data_5_6, check_data_5_7, check_data_5_8, check_data_5_9, check_data_5_10, check_data_5_11, check_data_5_12, check_data_5_13, check_data_5_14, check_data_5_15, check_data_5_16, check_data_5_17, check_data_5_18, check_data_5_19, check_data_5_20, check_data_5_21, check_data_5_22, check_data_5_23, check_data_5_24, check_data_5_25, check_data_5_26, check_data_5_27, check_data_5_28, check_data_5_29, check_data_5_30, check_data_5_31, check_data_5_32, check_data_5_33, check_data_5_34, check_data_5_35, check_data_5_36, check_data_5_37, check_data_5_38]
  · simp [states, check_data_6_0, check_data_6_1, check_data_6_2, check_data_6_3, check_data_6_4, check_data_6_5, check_data_6_6, check_data_6_7, check_data_6_8, check_data_6_9, check_data_6_10, check_data_6_11, check_data_6_12, check_data_6_13, check_data_6_14, check_data_6_15, check_data_6_16, check_data_6_17, check_data_6_18, check_data_6_19, check_data_6_20, check_data_6_21, check_data_6_22, check_data_6_23, check_data_6_24, check_data_6_25, check_data_6_26, check_data_6_27, check_data_6_28, check_data_6_29, check_data_6_30, check_data_6_31, check_data_6_32, check_data_6_33, check_data_6_34, check_data_6_35, check_data_6_36, check_data_6_37]
  · simp [states, check_data_7_0, check_data_7_1, check_data_7_2, check_data_7_3, check_data_7_4, check_data_7_5, check_data_7_6, check_data_7_7, check_data_7_8]
  · simp [states, check_data_8_0]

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
  fun i => ([3, 5, 9, 10, 11, 14, 25, 35, 37, 38, 51, 77, 87, 99, 105, 113, 122, 124][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 18,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 18, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 18,
    (312248687857232581554590708181470595072 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (312248687857232581554590708181470595072 : Nat).testBit (tableIndex x)) :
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
      (312248687857232581554590708181470595072 : Nat).testBit (tableIndex x)) : False := by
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
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 9]⟩,
    ⟨.and, [5, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 13]⟩,
    ⟨.and, [12, 14]⟩], 15⟩

lemma witness_legal : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    (312248687857232581554590708181470595072 : Nat).testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.L_meta_114903_aux

theorem PEqualNP.Outside.L_meta_114903 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248687857232581554590708181470595072 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248687857232581554590708181470595072 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  by_cases hs : 9 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_114903_aux.witness, PEqualNP.Outside.L_meta_114903_aux.witness_legal, Nat.le_trans (by decide) hs,
      PEqualNP.Outside.L_meta_114903_aux.witness_eval⟩
  · obtain ⟨C, hfan, hsize, hrep⟩ := h
    exact False.elim (PEqualNP.Outside.L_meta_114903_aux.rulesOut C hfan (by omega) hrep)
