import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114982_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 19 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 19) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 19)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 19)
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

def roots : List Nat := [121563, 145250, 323456, 394252, 477680, 495104, 520192]
def target : Nat := 14664
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (15, 3), (18, 13), (16, 11), (5, 6), (7, 11), (1, 12), (1, 6),
  (2, 3), (5, 8), (4, 6), (10, 13), (15, 11), (7, 3), (1, 3),
  (10, 8), (9, 11), (18, 11), (15, 12), (17, 13), (14, 11), (0, 3),
  (16, 3), (14, 12), (4, 3), (16, 6), (7, 8), (9, 3), (15, 13),
  (14, 3), (17, 12), (2, 13), (10, 3), (5, 13), (18, 8), (0, 12),
  (14, 6), (1, 8), (4, 11), (0, 11), (9, 6), (9, 12), (16, 12),
  (1, 13), (17, 8), (7, 6), (5, 12), (5, 11), (10, 11), (17, 11)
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
  if i < 112 then
    if i < 48 then
      if i < 16 then
        ([121563, 477680, 145250, 323456, 520192, 495104, 394252, 495116, 393179, 521228, 454540, 507746, 522736, 143712, 461152, 460800] : List Nat).getD (i - 0) 0
      else
        if i < 32 then
          ([8, 524160, 131424, 143360, 489968, 478716, 298496, 407406, 14146, 522082, 84176, 306944, 346576, 520200, 520544, 523776] : List Nat).getD (i - 16) 0
        else
          ([4095, 46607, 100864, 515803, 29183, 280960, 379037, 402724, 458722, 461836, 495112, 495456, 511984, 520176, 412128, 503808] : List Nat).getD (i - 32) 0
    else
      if i < 80 then
        if i < 64 then
          ([524172, 118784, 200831, 389072, 394604, 507758, 520064, 4674, 9984, 84184, 130035, 321920, 323464, 462188, 474978, 522971] : List Nat).getD (i - 48) 0
        else
          ([100872, 105026, 145258, 263176, 276298, 347608, 389080, 406540, 429580, 499266, 507392, 522094, 523788, 2779, 67584, 105034] : List Nat).getD (i - 64) 0
      else
        if i < 96 then
          ([121048, 131035, 131108, 132960, 141152, 245602, 264192, 327567, 364032, 383963, 389120, 396300, 406892, 429568, 442210, 461824] : List Nat).getD (i - 80) 0
        else
          ([477688, 493568, 503588, 513036, 520076, 521224, 521508, 523772, 524251, 3059, 3584, 4059, 16541, 18632, 20699, 29147] : List Nat).getD (i - 96) 0
  else
    if i < 176 then
      if i < 144 then
        if i < 128 then
          ([29171, 69747, 118792, 143720, 147298, 196720, 199008, 263496, 274176, 289152, 290688, 364040, 390152, 413164, 438028, 458624] : List Nat).getD (i - 112) 0
        else
          ([462176, 462336, 473440, 491506, 495140, 503552, 507407, 511996, 520228, 521580, 521984, 522080, 522240, 524130, 12, 72] : List Nat).getD (i - 128) 0
      else
        if i < 160 then
          ([1036, 2544, 4682, 12642, 13154, 16880, 28672, 35328, 44800, 45056, 51840, 56010, 60288, 61312, 63135, 67648] : List Nat).getD (i - 144) 0
        else
          ([84464, 105051, 117464, 126976, 131084, 132096, 132104, 132608, 135266, 143368, 145760, 215536, 232960, 258048, 262139, 262156] : List Nat).getD (i - 160) 0
    else
      if i < 208 then
        if i < 192 then
          ([263168, 272640, 319488, 327618, 327626, 362496, 376650, 380888, 389021, 390986, 393216, 393224, 394240, 394248, 395116, 395616] : List Nat).getD (i - 176) 0
        else
          ([402732, 403212, 403308, 405504, 413068, 454656, 458636, 458734, 460864, 461160, 461900, 473088, 475136, 477536, 487424, 491520] : List Nat).getD (i - 192) 0
      else
        if i < 224 then
          ([494080, 495176, 495468, 499274, 499327, 503564, 506208, 507722, 507744, 515067, 515807, 520264, 520688, 521996, 522092, 522397] : List Nat).getD (i - 208) 0
        else
          ([522448, 522592, 522624] : List Nat).getD (i - 224) 0

def w3_0 := unpackStates codebook 5 [12757853336875920643,248563686051022337,6609982591759]

def w4_0 := unpackStates codebook 16 [7711304967742558213,288582323019383042,2091078783166675731,246857970508522801,362822354944132101,238695204118134862,433284602992610053,73776281120307491,1082556209539988259]

def w4_1 := unpackStates codebook 16 [6863782726073122821,1106814590487963969,8647496246229168916,226046422756297734,8364323993754370566,3558703536920069635,2173305695788147229,67226146]

def w4_2 := unpackStates codebook 16 [4405093287569063940,10018013287524147743,395493306134303489,221525228189254673,1370222184357812997,7291641179572370460,1370228179880651298,504885925541642678,4]

def w4_3 := unpackStates codebook 15 [300089833210184196,2163707023739799059,109249680936206611,105557531523752457,1371633064505246725,658385376641287445,1677032326553879812,649926828135547909,39376193540]

def w5_0 := unpackStates codebook 16 [4689659006515941381,219832047072510722,3676064411352827137,1459733688505601795,2018197590662914821,10305647742686528517,165794276104667649,361696488122155267,29842966093234793,433026183601718018,1281]

def w5_1 := unpackStates codebook 16 [730442983547084805,434317022970776321,81913620666384408,90938425010686213,3605418478675428357,288522848056968199,7999804715602963973,577146869101168130,648808626605327361,288518456788228102,4445458931973]

def w5_2 := unpackStates codebook 16 [518486824314872069,289638893523502340,433478074089184773,11458578046873894990,31812187207172097,216861188146072321,1442565865814889733,2523188085957919490,361134839040312636,366765279155794441,73749798269879812]

def w5_3 := unpackStates codebook 16 [365924079712084486,18301388241502784,433192527584297226,72924026400539649,433192195177448459,505249789232088065,364235229821469956,649980718298104400,1302952125423812613,299774299307639571,290255715308884756]

def w5_4 := unpackStates codebook 16 [518486824236351493,3675225483979724036,216737557781546499,1082556067773482241,222404835595724068,2523424292484677894,5838161558052472323,383194101334167812]

def w5_5 := unpackStates codebook 16 [5838636567241752582,4757231954788680152,86136846273414420,8431323464115823367,2595205897208988679,73878540114068310,8801165155354878980,1442844124247753990,17415150372]

def w5_6 := unpackStates codebook 16 [5849895566712111110,868920104183419140,1099445664578143012,3390720190124544276,4759267974740771921,108440486032837727,4325065228]

def w5_7 := unpackStates codebook 16 [4759247101764960262,527208215943960065,3675460942831897169,3604309372811084123,9873352764064664617,2524596560370020865,2538893195085655]

def w5_8 := unpackStates codebook 16 [3684793348700372997,98273267079579909,107561997046391600,365972497097171716,72556922758332195,518478955884389125,4761716586932470154,289743523681730819,4402442368021]

def w5_9 := unpackStates codebook 16 [3608513625304989701,288523211652730374,433211996657427732,1022884471066729999,4692540844744655151,305455342517498385,111188328174439730,17263869475]

def w5_10 := unpackStates codebook 16 [2523147196342403077,3605418672400957788,730431986184946695,374366379301864462,2524553678980329993,81913638583271741,3112583308718999813,17210421769]

def w5_11 := unpackStates codebook 16 [806717492406976517,2524561251529212259,1444557098928524037,373242502155272508,3895089228044444433,9084890768005272580,288523250307435265,360607945274034708,69939742]

def w5_12 := unpackStates codebook 16 [3400785380214702085,111750178616848907,360613511733773603,1802848411528409648,7208894184877925168,3605418478578763012,649926830702527495,506657234495997746,9917096793092]

def w5_13 := unpackStates codebook 16 [4905550314108813829,648808712236172545,131504227909436180,1442283282547086340,1442285692146485276,289639000938186309,611104203343419412,3605418480034382849,2523147215737979911,263425]

def w5_14 := unpackStates codebook 16 [8940778861253755397,292177657591038216,2523147412719928626,2523142967427072328,3605484879826715905,303203542799352874,2523149478602212402,601093]

def w5_15 := unpackStates codebook 16 [662602184139473413,110111709393789708,1444534193344033284,109267273122119942,7075830136230777860,514369170398319620,289638877457901572,1018662399546622725,2571804960097315]

def w5_16 := unpackStates codebook 15 [518486824197826053,2523143057135109380,289639074221009665,291381615215580948,794042094779176227,514337525415358985,731559069473702923,2525113158616746753,4]

def w6_0 := unpackStates codebook 16 [1586398479219560454,6196851879575586,1585870722209874451,288528357560418563,892026503712538947,815718911994767954,89003284515275524,289638864541516805,577046809365512996,263425]

def w6_1 := unpackStates codebook 16 [360572752291270151,72904218017531652,216735738795328517,433192518994363654,72904219753317633,73749751029958405,361980127176820484,360580659443483148,577046839262839588,72902255292252422,74911943525271813,72904224736150533,438540213678441477,1025]

def w6_2 := unpackStates codebook 16 [4758339983180314630,433189995919377415,216174517398275329,216199200525058310,360576196922376454,433476966088709380,10738274763953864812,7928028617899114497,114286554322961154,8072144884062159360,10140812939821568,3677559648463946498,792921619969605898,4]

def w6_3 := unpackStates codebook 16 [505530183588127750,288518461116645783,73749751023114503,649929028351886853,2595204826635962178,434599653326652931,432908521093661701,144116962015053057,144200980115030278,144239458726774275,216735843854058753,522990424915969286,17264423684]

def w6_4 := unpackStates codebook 16 [433483584582457862,86417237472379449,216735739046986757,149463358779950342,73749751643833859,1514336518021079300,18022112287918082,288584436092896002,288518461116662023,13798888125629220,360580659443467010,47261811492]

def w6_5 := unpackStates codebook 16 [505811645579162118,360576055154680576,11823642317015955989,1303233561708659201,216776435489440531,522990424915447558,226310300899812356,4758339984002649862,1586398470764495879,1514340876606898598,119368497133650771,67436806]

def w6_6 := unpackStates codebook 16 [1586398492125036550,230810606235943443,531711734235336454,4829288518035524193,734938866175508807,73749751242556673,315538950846620677,289644850651139169]

def w6_7 := unpackStates codebook 16 [4758339983985737734,361980125751084039,288518461111149828,12476382745142187301,121356418384528129,72975845228347651,288518462528357381,86426033565410597,466726210618132741,73749837543376129,9901007724804]

def w6_8 := unpackStates codebook 16 [288518482927157255,288523065573312051,446986665458866981,311034295932421377,891998620734602021,13057065639277757221,73843424326911489,13489412285841159172,72547100118024449,360571382300673029]

def w6_9 := unpackStates codebook 16 [289688354390409223,288591303795629379,72555960635317827,111570760602960645,865907239944326241,383373320860666961,6864335003049480708,1025]

def w6_10 := unpackStates codebook 16 [288556956925427719,89582727069794627,1464238334158127876,15011074118804132357,6990819376166470657,16096148245635293469,530381247897857]

def w6_11 := unpackStates codebook 16 [866099628670582791,891998630683355730,15299295597086124882,7084729568385434625,315615160833102340,6990724968468285010,70603276]

def w6_12 := unpackStates codebook 16 [289743329971798023,6991016270464619843,378878534292292356,288659469224329758,289710336066532404,5130448820043366452,288591235082421505,7135110503260563763]

def w6_13 := unpackStates codebook 16 [5844833393300340742,4769401393610445065,5839287469606044714,4760675669327696140,366255346282529845,807177]

def w6_14 := unpackStates codebook 16 [3676070982667337734,667105784790330373,4756975515848888588,306812317042213255,3676068697798878476,360576416519292161,432824010766893572,289644468968359169,17264161572]

def w6_15 := unpackStates codebook 16 [4758339983281094662,3676346315893376007,288658369668580609,14133425950133698852,74974753072677121,86417220443972612,2256598430477517829,1133880766697809]

def w6_16 := unpackStates codebook 16 [4756939205500862470,3261173667281968900,3892518707263717892,4769316686973387273,303437941329432841,4762012365976003650,446442420071106051,73750107857881857,4]

def w6_17 := unpackStates codebook 16 [1514347473728634886,290273307494786563,98572334208517668,289710336000275204,89565135957658434,300406496850686724,811223180479056194,610564]

def w6_18 := unpackStates codebook 16 [5845402940373925894,111750247339082257,3676075381521062210,289639074489964805,290273307494782756,2595204873880603458,360613580318114058,798545763126166025,4]

def w6_19 := unpackStates codebook 16 [4758346597413355526,291334517783861513,807016264307586370,731295117964608565,73748334036387073,291327743458870277,360609100683356196,1663240267545907481,83327678484381962,1029]

def w6_20 := unpackStates codebook 16 [289638858181181446,1802638335987220772,74311842083900210,360576052185400325,289638876355626500,1514340898165625350,4828428364828182024,434621643558813960,649926855147979777,7351283092637878082,649926988844524098]

def w6_21 := unpackStates codebook 16 [2595206986803118598,3692680398692877569,2023592895092892423,434694211326248456,289638877811246081,582377228768664085,289639069657403142,291399185964599633,1131488516965442]

def w6_22 := unpackStates codebook 16 [4756975506497733126,78571152531915821,2595204787295486981,290206417657599233,290255716315890754,2816271508463224341,360580530544378122,433196856881841187,2525113270269575463,4]

def w6_23 := unpackStates codebook 4 [433476966088713734,82195112739145224,27506078124805]

def w7_0 := unpackStates codebook 16 [360576055154577416,9014913099973380,577710918516212482,289638876367159351,4037481485476168485,3748126291833061888,144154804921630982,577693322101982723,289638876367159329,144116949146928466,7327162751321603,383373337818432258,73749751025240068,1029]

def w7_1 := unpackStates codebook 16 [288518461116654087,360576055154585863,433192437289583729,1658456065756628225,5909854112970899986,289638876369454085,360576055154681111,73749751050737412,73749751343219717,433244973715190021,289638877189375233,289638876367138342,289638876367138854]

def w7_2 := unpackStates codebook 16 [360576055741906952,1595967537487950852,2739421143239820803,2739319975302070706,591383345607616003,432831776067748102,73748351753127169,289639018154755077,74947127859550020,4901047797014594565,14718894296879399183,67436801]

def w7_3 := unpackStates codebook 16 [366200070032457736,14939288808464798468,7062777835072783617,133245434048152587,288751965639500292,315538041857128034,4571448776655440241]

def w7_4 := unpackStates codebook 16 [289638876367159304,6993071014310670623,815718911995633951,289661129062633988,5909898441297495363,3748126292121488388,366200267617927434,4]

def w7_5 := unpackStates codebook 16 [290206202892255239,290273308770370642,442764557904381989,3892518775849025802,360580595186946564,289638876954433028,2896944879845705253,291332103621313793,146089959312917586,4419538520067]

def w7_6 := unpackStates codebook 4 [289639018151477767,4540844502017179956,4419538520085]

def w8_0 := unpackStates codebook 1 [289638876367159303]

def stateIndex : Nat → StateIndex
  | 3 => .block w3_0
  | 4 => .branch [121563, 323456, 462176, 521228] (.branch [121563, 143712, 323456, 394252, 461152] (.block w4_0) (.block w4_1)) (.branch [145250, 389072, 495104, 520200] (.block w4_2) (.block w4_3))
  | 5 => .branch [121563, 145250, 346576, 495116, 520192] (.branch [121563, 141152, 323456, 495104, 521228] (.branch [46607, 145250, 393179, 495104, 521228] (.branch [4095, 121563, 323456, 394252, 461152] (.block w5_0) (.block w5_1)) (.branch [100864, 121563, 145250, 323456, 394252, 489968] (.block w5_2) (.block w5_3))) (.branch [121563, 145250, 306944, 394252, 477680, 503808] (.branch [121563, 143712, 323456, 394252, 477680, 495116] (.block w5_4) (.block w5_5)) (.branch [121563, 145250, 323456, 394252, 474978, 522736] (.block w5_6) (.block w5_7)))) (.branch [121563, 454540, 477680, 499266, 520192] (.branch [121563, 323456, 403308, 495104, 520192] (.branch [121563, 199008, 323456, 394252, 520192] (.block w5_8) (.block w5_9)) (.branch [121563, 323456, 477680, 499266, 521228] (.block w5_10) (.block w5_11))) (.branch [145250, 389120, 393179, 477680, 495116] (.branch [145250, 263176, 346576, 495104, 520192] (.block w5_12) (.block w5_13)) (.branch [145250, 393179, 495104, 520176, 521228] (.block w5_14) (.branch [379037, 393179, 477680, 495104, 521228] (.block w5_15) (.block w5_16)))))
  | 6 => .branch [121563, 145250, 323456, 394252, 477688, 495104, 520192] (.branch [121563, 141152, 323456, 394252, 495104, 520192] (.branch [29183, 145250, 393179, 394252, 477680, 520192] (.branch [12, 121563, 145250, 323456, 477680, 495104, 520192] (.block w6_0) (.branch [9984, 121563, 145250, 477680, 495104, 521228] (.block w6_1) (.block w6_2))) (.branch [84176, 121563, 323456, 394252, 507746, 520192] (.block w6_3) (.branch [118792, 121563, 145250, 323456, 477680, 495104] (.block w6_4) (.block w6_5)))) (.branch [121563, 145250, 323456, 394252, 412128, 495104, 520192] (.branch [121563, 145250, 200831, 477680, 495104, 521228] (.block w6_6) (.branch [121563, 145250, 298496, 393179, 394252, 477680, 520192] (.block w6_7) (.block w6_8))) (.branch [121563, 145250, 323456, 394252, 461836, 477680, 520192] (.block w6_9) (.branch [121563, 145250, 323456, 394252, 477680, 495104, 522736] (.block w6_10) (.block w6_11))))) (.branch [121563, 323456, 394252, 477680, 507746, 523776] (.branch [121563, 145250, 393179, 477680, 495104, 521228] (.branch [121563, 145250, 323456, 477680, 495104, 520200] (.block w6_12) (.branch [121563, 145250, 323456, 478716, 495116, 520192] (.block w6_13) (.block w6_14))) (.branch [121563, 145250, 454540, 477680, 507746, 520192] (.block w6_15) (.branch [121563, 306944, 394252, 477680, 507746, 520192] (.block w6_16) (.block w6_17)))) (.branch [145250, 323456, 402724, 477680, 495116, 520192] (.branch [121563, 323456, 477680, 495104, 507746, 521228] (.block w6_18) (.branch [121563, 454540, 458734, 477680, 495104, 520192] (.block w6_19) (.block w6_20))) (.branch [145250, 393179, 394252, 495104, 511984, 520192] (.block w6_21) (.branch [379037, 393179, 394252, 477680, 495104, 520192] (.block w6_22) (.block w6_23)))))
  | 7 => .branch [121563, 145250, 323456, 394252, 477680, 478716, 495104, 520192] (.branch [100864, 121563, 145250, 323456, 394252, 477680, 520192] (.block w7_0) (.branch [121563, 145250, 280960, 323456, 394252, 477680, 495104, 520192] (.block w7_1) (.block w7_2))) (.branch [121563, 145250, 323456, 477680, 495104, 495116, 520192] (.branch [121563, 145250, 323456, 394252, 477680, 495104, 520192, 523776] (.block w7_3) (.block w7_4)) (.branch [145250, 323456, 394252, 402724, 477680, 495104, 520192] (.block w7_5) (.block w7_6)))
  | 8 => .block w8_0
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
private lemma c3_0 : w3_0.all (blocked 3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_0 : w4_0.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_1 : w4_1.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_2 : w4_2.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_3 : w4_3.all (blocked 4) = true := by decide +kernel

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
private lemma c5_6 : w5_6.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_7 : w5_7.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_8 : w5_8.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_9 : w5_9.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_10 : w5_10.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_11 : w5_11.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_12 : w5_12.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_13 : w5_13.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_14 : w5_14.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_15 : w5_15.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_16 : w5_16.all (blocked 5) = true := by decide +kernel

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
private lemma c8_0 : w8_0.all (blocked 8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedStates (s : Nat) (hs : s ≤ 8) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c3_0]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c4_0, c4_1, c4_2, c4_3]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11, c5_12, c5_13, c5_14, c5_15, c5_16]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11, c6_12, c6_13, c6_14, c6_15, c6_16, c6_17, c6_18, c6_19, c6_20, c6_21, c6_22, c6_23]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, List.all_nil, Bool.true_and, Bool.and_true, c8_0]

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
            (Run.perm (sortState_perm ys).symm h))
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
  exact impossibleState s hs _ (listed_mem hblocked) (Run.perm (sortState_perm ws).symm hrun)

private def rowInput (r : Fin 19) : Fin 7 → Bool :=
  fun i => ([1, 3, 8, 9, 17, 18, 19, 21, 22, 39, 46, 53, 67, 70, 85, 101, 113, 122, 124][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 19,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 19, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 19,
    (((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 19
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
      have h21 : truthMask < 2 ^ 19 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 8)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) : Nat).testBit (tableIndex x)) : False := by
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
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 13]⟩,
    ⟨.or, [14, 12]⟩], 15⟩

lemma witness_legal : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    (((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) : Nat).testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.L_meta_114982_aux

theorem PEqualNP.Outside.L_meta_114982 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit ((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit ((312 * 1000000000000000000 + 248725886992537815) * 1000000000000000000 + 207093895388768768) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  by_cases hs : 9 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_114982_aux.witness, PEqualNP.Outside.L_meta_114982_aux.witness_legal, Nat.le_trans (by decide) hs,
      PEqualNP.Outside.L_meta_114982_aux.witness_eval⟩
  · obtain ⟨C, hfan, hsize, hrep⟩ := h
    exact False.elim (PEqualNP.Outside.L_meta_114982_aux.rulesOut C hfan (by omega) hrep)
