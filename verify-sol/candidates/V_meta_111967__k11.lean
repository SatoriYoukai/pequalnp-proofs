import PEqualNP.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Insert

namespace PEqualNP.Outside.V_meta_111967__k11_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 29 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 29) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 29)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 29)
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

def roots : List Nat := [516467886, 344774452, 1120711, 417456632, 520224256, 536739840]
def target : Nat := 535878016
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (16, 11), (2, 20), (17, 24), (9, 12), (13, 15), (1, 7), (5, 15),
  (5, 23), (19, 20), (18, 21), (6, 8), (6, 7), (9, 14), (13, 7),
  (16, 24), (1, 11), (16, 12), (0, 20), (10, 26), (4, 8), (17, 20),
  (2, 12), (19, 23), (13, 21), (13, 14), (2, 8), (19, 24), (3, 7),
  (13, 11), (1, 20), (16, 14), (10, 15), (4, 21), (4, 14), (17, 21),
  (10, 11), (13, 27), (16, 7), (6, 21), (5, 8), (16, 8), (19, 26),
  (16, 20), (13, 25), (9, 24), (2, 7), (2, 11), (13, 22), (5, 7),
  (10, 12), (4, 23), (19, 21), (0, 11), (16, 21), (3, 21), (6, 20),
  (18, 20), (5, 22), (0, 8), (5, 14), (10, 14), (19, 25), (2, 15),
  (2, 23), (2, 26), (10, 24), (0, 12), (9, 26), (19, 22), (19, 28),
  (16, 27), (0, 7), (3, 23), (3, 27), (10, 28), (6, 11), (6, 12),
  (18, 24), (3, 22)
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
  if i < 1312 then
    if i < 656 then
      if i < 320 then
        if i < 160 then
          if i < 80 then
            if i < 32 then
              if i < 16 then
                ([536739840, 1120711, 417456632, 520224256, 344774452, 516467886, 536794932, 516751294, 2182, 344776630, 536784046, 534904824, 276873520, 119414279, 1055110, 16646655] : List Nat).getD (i - 0) 0
              else
                ([521273287, 131071, 536811975, 418511359, 335599104, 535750200, 536805310, 402776064, 192096459, 536870400, 536863224, 536742022, 415277224, 20403025, 345890807, 6534] : List Nat).getD (i - 16) 0
            else
              if i < 48 then
                ([521272832, 418505208, 520224704, 533331630, 418453959, 521214407, 417462776, 1048576, 534897144, 534904320, 65984, 71680, 417333248, 520093696, 536797110, 396287799] : List Nat).getD (i - 32) 0
              else
                if i < 64 then
                  ([4356, 335599364, 276877620, 343988016, 345823028, 485283636, 529323828, 503360512, 515943592, 1050758, 516423680, 55092, 516425862, 517586415, 529399604, 344719360] : List Nat).getD (i - 48) 0
                else
                  ([516484542, 344491044, 485357564, 518647294, 516743094, 534691503, 520158720, 345825206, 516472238, 535752382, 417391032, 516740916, 171976842, 518565038, 533245102, 503360646] : List Nat).getD (i - 64) 0
          else
            if i < 112 then
              if i < 96 then
                ([415279278, 516488878, 344493222, 403831239, 44206, 517516462, 417382704, 536746374, 516730030, 520148480, 269605319, 536788992, 268484608, 536789296, 385932800, 72128] : List Nat).getD (i - 80) 0
              else
                ([1118529, 536805824, 520150528, 536811520, 417382832, 536739968, 536744196, 128, 415293880, 517544391, 1052932, 417448432, 520216064, 536862720, 536862711, 520224390] : List Nat).getD (i - 96) 0
            else
              if i < 128 then
                ([536794624, 344774580, 277993975, 520224384, 344768816, 536815819, 1055111, 336715719, 535822336, 75979, 417374376, 536741888, 536868729, 345840071, 417458680, 516489150] : List Nat).getD (i - 112) 0
              else
                if i < 144 then
                  ([344507700, 503381504, 534708159, 13107374, 402776512, 402782208, 534903288, 534904768, 2048, 140583112, 417399232, 417458686, 276873648, 533594046, 1120704, 20119617] : List Nat).getD (i - 128) 0
                else
                  ([417460732, 520165376, 268488964, 344842036, 364894069, 535894471, 520224516, 533528510, 535953407, 536826705, 536870574, 259997391, 344776500, 348968894, 417456128, 483194812] : List Nat).getD (i - 144) 0
        else
          if i < 240 then
            if i < 192 then
              if i < 176 then
                ([520216576, 521273153, 532807336, 534773760, 536780968, 276877616, 335599360, 344774448, 352245759, 418381824, 418509305, 516488638, 516489134, 518848446, 520137728, 523763537] : List Nat).getD (i - 160) 0
              else
                ([528613168, 535945720, 535952896, 86865, 335666688, 484571128, 517472256, 521142272, 536742016, 2179408, 276939248, 344495396, 344770096, 416356807, 417456576, 516464808] : List Nat).getD (i - 176) 0
            else
              if i < 208 then
                ([520222720, 521273280, 2176, 276875702, 283165176, 344774144, 418511352, 504437191, 504479175, 516549806, 517799870, 71814, 117448192, 277944775, 335601152, 344512036] : List Nat).getD (i - 192) 0
              else
                if i < 224 then
                  ([345611751, 403773895, 418435380, 482911404, 528612864, 536796983, 4, 1114560, 192020480, 276824064, 336665031, 344776628, 402653184, 415359144, 484565496, 516537518] : List Nat).getD (i - 208) 0
                else
                  ([516685824, 520224512, 521197316, 532807168, 536740096, 536870904, 1054727, 1120256, 3539281, 192094281, 335544320, 344512308, 415236096, 415238278, 417460728, 503318662] : List Nat).getD (i - 224) 0
          else
            if i < 272 then
              if i < 256 then
                ([515964856, 517865471, 518119928, 526515912, 536743936, 536869375, 536870855, 256, 72135, 1116355, 121593687, 134094847, 276879798, 335601542, 483188662, 503316480] : List Nat).getD (i - 240) 0
              else
                ([512548790, 516459686, 518914046, 535756734, 536747527, 536868860, 536870708, 4096, 192100815, 344772916, 344774404, 417390648, 478992180, 516457508, 536794928, 536853999] : List Nat).getD (i - 256) 0
            else
              if i < 288 then
                ([123384, 130560, 1054855, 1055175, 119480263, 343988020, 415279272, 483186484, 503360640, 520152576, 533266094, 535691264, 535754556, 536750218, 536793396, 536794884] : List Nat).getD (i - 272) 0
              else
                if i < 304 then
                  ([536804927, 283408, 1179647, 14680568, 20316160, 119406592, 344512292, 467790328, 512546612, 516751292, 517520814, 518123000, 527695563, 534828848, 536798776, 536866302] : List Nat).getD (i - 288) 0
                else
                  ([14803448, 16777215, 117571072, 119537663, 184625152, 344511796, 344753188, 344840180, 417464319, 418503159, 468969979, 485351928, 486332212, 486408191, 516484270, 518581694] : List Nat).getD (i - 304) 0
      else
        if i < 480 then
          if i < 400 then
            if i < 352 then
              if i < 336 then
                ([518644216, 520224767, 521265095, 530372404, 530448375, 535429118, 535615284, 7687, 1049031, 1966087, 16646144, 16718335, 276856864, 343990192, 344723716, 344842166] : List Nat).getD (i - 320) 0
              else
                ([345767936, 345825079, 395108148, 415300030, 435680249, 503381894, 515943598, 516692358, 529399296, 533331456, 534380527, 534817960, 534839224, 535691260, 535821880, 10378] : List Nat).getD (i - 336) 0
            else
              if i < 368 then
                ([65536, 9230132, 18223617, 67900932, 67950388, 101190662, 344457216, 345954103, 396285748, 417335430, 516468142, 517789492, 519699967, 520007167, 520095878, 522190343] : List Nat).getD (i - 352) 0
              else
                if i < 384 then
                  ([535816184, 536477696, 2178, 58936, 65470, 1120707, 9175348, 15597624, 20405207, 20447231, 51513347, 118359552, 119414407, 190980104, 192151551, 201271807] : List Nat).getD (i - 368) 0
                else
                  ([276879156, 335578112, 335599412, 335601286, 344776503, 344850431, 352245556, 396287927, 402694144, 416397807, 485285814, 512556852, 516434058, 516467880, 516471982, 516554751] : List Nat).getD (i - 384) 0
          else
            if i < 432 then
              if i < 416 then
                ([529326006, 535342254, 535746356, 535822335, 536587503, 536788398, 536788655, 536800702, 384, 2438, 1120646, 13151406, 16863744, 19284496, 101231790, 113773742] : List Nat).getD (i - 400) 0
              else
                ([192379867, 344784830, 351196988, 362731317, 364828468, 378330934, 382525374, 395237172, 402696326, 402702336, 419422719, 483196862, 512556982, 516465704, 516466862, 516467846] : List Nat).getD (i - 416) 0
            else
              if i < 448 then
                ([519613614, 533200896, 533518132, 534293678, 536740224, 536740351, 536783872, 536784040, 536799231, 536811968, 536866555, 6144, 6278, 65601, 335861520, 363779892] : List Nat).getD (i - 432) 0
              else
                if i < 464 then
                  ([417391096, 417456568, 417456633, 482913454, 485228544, 503430144, 512273574, 516467884, 517520559, 518520832, 518838068, 520224640, 529268736, 533249710, 536745984, 536805038] : List Nat).getD (i - 448) 0
                else
                  ([536805055, 536805441, 536870846, 536870910, 57270, 68038, 70084, 71940, 128889, 317236, 1120710, 101190790, 268484864, 276859046, 277140272, 343990198] : List Nat).getD (i - 464) 0
        else
          if i < 560 then
            if i < 512 then
              if i < 496 then
                ([345825207, 403823047, 411164976, 415280302, 415343080, 418425006, 469890560, 479065908, 503360686, 503442432, 512273444, 516467712, 516472495, 516533742, 516730302, 516734638] : List Nat).getD (i - 480) 0
              else
                ([517909679, 521186438, 529399734, 534686894, 536773668, 536789248, 536800958, 511, 7471307, 13109422, 33510399, 239611022, 268488704, 335580294, 344459398, 344501422] : List Nat).getD (i - 496) 0
            else
              if i < 528 then
                ([348970942, 378331062, 417333376, 417390776, 417456296, 485090812, 485359614, 516734382, 516746686, 518958270, 520006830, 520224321, 529137188, 533638830, 535735470, 536521902] : List Nat).getD (i - 512) 0
              else
                if i < 544 then
                  ([536775846, 536793088, 138420360, 171976846, 172010670, 192030858, 344721542, 344769844, 345803942, 402776192, 402778246, 418437558, 418511303, 448833706, 507554954, 516746942] : List Nat).getD (i - 528) 0
                else
                  ([516751022, 517778606, 518581438, 518827182, 520095744, 521271751, 533261998, 533507246, 534424751, 534899192, 534904448, 536783022, 536784006, 536795060, 49456, 1054983] : List Nat).getD (i - 544) 0
          else
            if i < 608 then
              if i < 576 then
                ([1114177, 1118660, 1128911, 180889774, 185678279, 268491142, 276873524, 343982384, 402778112, 486399991, 516467882, 516484798, 518571316, 520154624, 521199494, 530440183] : List Nat).getD (i - 560) 0
              else
                if i < 592 then
                  ([534642688, 535473326, 536739844, 536789424, 536805311, 536811654, 536822096, 536860533, 536862516, 536864377, 536870534, 134, 1118657, 16646521, 20445049, 173095375] : List Nat).getD (i - 576) 0
                else
                  ([192096463, 277922096, 344719364, 344774180, 344840053, 403814855, 411091248, 417382904, 417456636, 418505209, 516488622, 517806535, 520224260, 520224646, 521272897, 521272966] : List Nat).getD (i - 592) 0
            else
              if i < 624 then
                ([533255716, 534380206, 535428782, 535742000, 535820153, 536793348, 536795135, 536796672, 536796980, 536809793, 536865278, 536870777, 132, 41128, 54784, 69953] : List Nat).getD (i - 608) 0
              else
                if i < 640 then
                  ([72070, 1053127, 1120516, 1120577, 1171447, 13369790, 16646318, 20386369, 119412225, 192377689, 268550144, 268550592, 268556288, 276856992, 276873216, 276879792] : List Nat).getD (i - 624) 0
                else
                  ([277659956, 277977575, 277993927, 297259889, 335593472, 335599108, 335601536, 336647680, 336714183, 343987712, 344757540, 344768512, 344770100, 344770352, 344774582, 345104375] : List Nat).getD (i - 640) 0
    else
      if i < 976 then
        if i < 816 then
          if i < 736 then
            if i < 688 then
              if i < 672 then
                ([345873895, 352245694, 361617204, 385998336, 396353527, 402710528, 403755268, 415236224, 415285552, 417382400, 417397176, 417456504, 417462782, 418503111, 418507262, 418509308] : List Nat).getD (i - 656) 0
              else
                ([469816832, 485283764, 515940520, 516465836, 516816830, 517578215, 517734400, 517857271, 520142848, 520159104, 520219648, 520222208, 520224430, 521256391, 521263559, 521273092] : List Nat).getD (i - 672) 0
            else
              if i < 704 then
                ([524418698, 529137318, 532807608, 533331590, 533331902, 534773423, 534845888, 535815801, 535822014, 535953400, 536761104, 536803260, 536805376, 536826368, 536853678, 536860660] : List Nat).getD (i - 688) 0
              else
                if i < 720 then
                  ([536863168, 536868733, 536868857, 536868864, 536870783, 337, 2052, 2054, 6528, 33828, 55088, 71808, 72134, 73801, 73928, 82256] : List Nat).getD (i - 704) 0
                else
                  ([130734, 1118533, 1118663, 1120390, 1120583, 1966591, 1973767, 2162752, 3276865, 3625809, 7547083, 12583080, 15598079, 15656504, 16646207, 16648703] : List Nat).getD (i - 720) 0
          else
            if i < 768 then
              if i < 752 then
                ([18305873, 19354449, 20126151, 20129995, 20140881, 20382033, 20398673, 20927319, 33510265, 51587275, 102309319, 118365703, 118416952, 119408135, 119488207, 119496535] : List Nat).getD (i - 736) 0
              else
                ([121577031, 121591633, 141638095, 181152190, 188819594, 191047883, 192882895, 201271547, 259993291, 268470406, 276856868, 276861220, 276939056, 276945200, 279036272, 335578116] : List Nat).getD (i - 752) 0
            else
              if i < 784 then
                ([335580160, 335582468, 343966752, 343983408, 343986484, 343987972, 344457220, 344506672, 344509878, 344579750, 344753460, 344770356, 344839988, 344842230, 345888629, 345890612] : List Nat).getD (i - 768) 0
              else
                if i < 800 then
                  ([346937204, 348051317, 348685486, 348968892, 355981137, 364896247, 398450551, 402694272, 415277228, 415277480, 415285680, 415293608, 415359416, 415801518, 416414207, 417376424] : List Nat).getD (i - 784) 0
                else
                  ([417384886, 417386800, 418388358, 451011064, 482905254, 483186612, 485092862, 485270700, 485291964, 486406140, 503318528, 503371264, 504496071, 512265382, 515942574, 515943558] : List Nat).getD (i - 800) 0
        else
          if i < 896 then
            if i < 848 then
              if i < 832 then
                ([516423808, 516423854, 516465832, 516473136, 516554414, 516741044, 516741054, 516743608, 517510436, 517520815, 518121976, 518127608, 518646270, 518651390, 519634366, 519683567] : List Nat).getD (i - 816) 0
              else
                ([519695870, 519962624, 520137856, 520148736, 520224593, 521148806, 522321472, 523501121, 528531760, 529325876, 529391412, 530448180, 532807296, 532807342, 533310638, 533331886] : List Nat).getD (i - 832) 0
            else
              if i < 864 then
                ([533593774, 534249472, 534314926, 534321607, 534363631, 534831024, 534904488, 534904830, 535363518, 535424510, 535689212, 535691060, 535691262, 535750328, 535951871, 535953351] : List Nat).getD (i - 848) 0
              else
                if i < 880 then
                  ([536553675, 536740014, 536740177, 536746368, 536756752, 536790324, 536795070, 536797624, 536800430, 536804798, 536805294, 536813641, 536813768, 536865966, 536868863, 536870907] : List Nat).getD (i - 864) 0
                else
                  ([174, 203, 2051, 4352, 4484, 4609, 8200, 10382, 16912, 21264, 36006, 44032, 50736, 59391, 65087, 65664] : List Nat).getD (i - 880) 0
          else
            if i < 928 then
              if i < 912 then
                ([65856, 67718, 67779, 68032, 75776, 81615, 86528, 89943, 114159, 122871, 122880, 126715, 317232, 1048704, 1048897, 1053060] : List Nat).getD (i - 896) 0
              else
                ([1055108, 1116614, 1120708, 1137623, 1162735, 1397585, 2097488, 2446160, 3217863, 3232081, 4063575, 4194442, 4204682, 13117614, 16646395, 16646452] : List Nat).getD (i - 912) 0
            else
              if i < 944 then
                ([16650751, 16712191, 16722431, 16733183, 16842752, 17897927, 17912641, 17956865, 18961232, 19005440, 19326520, 19398655, 20054016, 20127817, 20185087, 20321105] : List Nat).getD (i - 928) 0
              else
                if i < 960 then
                  ([20333393, 20337424, 20386113, 20398416, 20403029, 20405073, 20406103, 20413403, 32391736, 33489407, 33564810, 53676099, 53959507, 101198990, 101457414, 119409670] : List Nat).getD (i - 944) 0
                else
                  ([119410179, 119412228, 119414535, 119479815, 121511767, 133039672, 134086656, 140582984, 141633739, 167782400, 171966464, 171974664, 171981198, 172501134, 173087175, 173091019] : List Nat).getD (i - 960) 0
      else
        if i < 1136 then
          if i < 1056 then
            if i < 1008 then
              if i < 992 then
                ([174139594, 180889770, 185673923, 187902017, 190916808, 191030840, 191045705, 191259160, 192028875, 192094408, 192100555, 192102095, 192117723, 192363211, 192375515, 239611018] : List Nat).getD (i - 976) 0
              else
                ([239877774, 259997263, 268486790, 269539718, 276826246, 276828420, 276857120, 276873248, 276873264, 276877572, 276878128, 277924278, 277928374, 281067960, 281592254, 283230712] : List Nat).getD (i - 992) 0
            else
              if i < 1024 then
                ([285131263, 335546502, 335548676, 335594496, 335595008, 335597828, 335599376, 335664640, 335665088, 336385540, 336650118, 336698823, 343932928, 343968934, 343986480, 343987744] : List Nat).getD (i - 1008) 0
              else
                if i < 1040 then
                  ([343987968, 344055792, 344491172, 344491300, 344497574, 344507428, 344512000, 344514214, 344575478, 344725894, 344755366, 344757796, 344768944, 344770998, 344772868, 344772912] : List Nat).getD (i - 1024) 0
                else
                  ([344773940, 344774192, 344774196, 344774400, 344774436, 344774453, 344774590, 344774655, 344776502, 344842228, 344842231, 345053639, 345577927, 345628151, 345628647, 345823156] : List Nat).getD (i - 1040) 0
          else
            if i < 1088 then
              if i < 1072 then
                ([345823223, 345883120, 345888756, 345889271, 345890304, 345890759, 345956151, 351066108, 352245567, 352313343, 352441856, 355718721, 364860241, 369088511, 378047526, 378047654] : List Nat).getD (i - 1056) 0
              else
                ([387898887, 395239223, 396230656, 396285749, 396285751, 396287798, 402579455, 402655366, 402696192, 402717062, 402719168, 402724864, 402776320, 402780160, 402780420, 403757446] : List Nat).getD (i - 1072) 0
            else
              if i < 1104 then
                ([403824640, 404873552, 409067720, 411164672, 415242630, 415268896, 415271078, 415279274, 415281580, 415300024, 415342760, 415348904, 415358976, 415359480, 415365294, 416325800] : List Nat).getD (i - 1088) 0
              else
                if i < 1120 then
                  ([417388976, 417407176, 417415504, 417440232, 417448384, 417456376, 417456432, 417456560, 417456616, 417456624, 417458683, 417459710, 417460729, 417461241, 417462268, 417462780] : List Nat).getD (i - 1104) 0
                else
                  ([418384006, 418445758, 418494959, 418510848, 418511358, 419299839, 423097169, 434233848, 435413497, 435639121, 448833704, 451013112, 451013114, 453109760, 460581067, 467788280] : List Nat).getD (i - 1120) 0
        else
          if i < 1216 then
            if i < 1168 then
              if i < 1152 then
                ([468920523, 469884928, 469892608, 478994358, 479059968, 482387112, 482408104, 482903076, 482910376, 482913452, 482997932, 483172520, 483196860, 483260348, 484496896, 484571132] : List Nat).getD (i - 1136) 0
              else
                ([484573176, 485349364, 485352956, 485359612, 486277120, 486334390, 486349255, 503323014, 503350272, 503352454, 503360650, 503364608, 503373312, 503376896, 503381888, 503439360] : List Nat).getD (i - 1152) 0
            else
              if i < 1184 then
                ([503447040, 504495559, 507554952, 512263204, 512273572, 512548660, 512556980, 513392103, 515899392, 515901574, 515942568, 515943424, 515943552, 516465838, 516466856, 516467748] : List Nat).getD (i - 1168) 0
              else
                if i < 1200 then
                  ([516467840, 516467878, 516467887, 516475318, 516478464, 516484526, 516488366, 516533422, 516533487, 516537774, 516546560, 516550078, 516553902, 516744760, 516749244, 516750782] : List Nat).getD (i - 1184) 0
                else
                  ([516750848, 516751278, 516751295, 516816894, 516816895, 517020103, 517062127, 517586094, 517586375, 517602815, 517603311, 517799871, 517848559, 517914287, 517930943, 518123006] : List Nat).getD (i - 1200) 0
          else
            if i < 1264 then
              if i < 1232 then
                ([518645244, 518646958, 518651902, 518782976, 518906360, 518909438, 518911996, 518975166, 518979518, 519569408, 519641543, 519897022, 519962623, 520006847, 520007102, 520028094] : List Nat).getD (i - 1216) 0
              else
                if i < 1248 then
                  ([520028159, 520142336, 520150662, 520150912, 520207360, 520214528, 520220160, 520223744, 520224257, 520224264, 520224329, 520224456, 520224459, 520224564, 520224576, 520224577] : List Nat).getD (i - 1232) 0
                else
                  ([520224708, 521144454, 521207686, 521265600, 521273222, 522067463, 522321744, 523719505, 524287831, 524418560, 524418568, 524418696, 527640779, 528613172, 529312804, 529334068] : List Nat).getD (i - 1248) 0
            else
              if i < 1280 then
                ([529399332, 529399796, 530374582, 530389447, 530579255, 532676469, 532717736, 533272710, 533314734, 533323944, 533327022, 533331492, 533331624, 533331628, 533331950, 533463040] : List Nat).getD (i - 1264) 0
              else
                if i < 1296 then
                  ([533593600, 533593908, 533594044, 533642927, 533655230, 533659582, 534577086, 534642687, 534687407, 534691502, 534697780, 534708158, 534757359, 534900216, 534902776, 534904624] : List Nat).getD (i - 1280) 0
                else
                  ([535625662, 535733288, 535750204, 535752248, 535815736, 535817979, 535818238, 536390830, 536663860, 536740043, 536741891, 536742018, 536744192, 536744449, 536748040, 536778020] : List Nat).getD (i - 1296) 0
  else
    if i < 1968 then
      if i < 1632 then
        if i < 1472 then
          if i < 1392 then
            if i < 1344 then
              if i < 1328 then
                ([536780800, 536781996, 536783016, 536784000, 536784302, 536784383, 536788142, 536790576, 536791478, 536793392, 536794660, 536794880, 536797108, 536799097, 536803132, 536804864] : List Nat).getD (i - 1312) 0
              else
                ([536805172, 536805302, 536805308, 536807619, 536807878, 536809924, 536811780, 536815616, 536821455, 536829783, 536849647, 536849902, 536855024, 536861175, 536862208, 536862663] : List Nat).getD (i - 1328) 0
            else
              if i < 1360 then
                ([536862888, 536868660, 536869319, 536869368, 536870399, 536870568, 536870737, 536870838, 536870848, 536870895, 536870903, 536870908, 7, 56, 260, 308] : List Nat).getD (i - 1344) 0
              else
                if i < 1376 then
                  ([448, 455, 504, 1536, 2180, 2222, 3078, 3206, 3246, 4100, 5636, 6151, 6279, 6404, 6532, 7680] : List Nat).getD (i - 1360) 0
                else
                  ([7815, 8191, 10414, 11406, 16656, 20992, 42024, 43182, 44166, 44200, 44202, 48558, 48815, 53556, 55044, 57143] : List Nat).getD (i - 1376) 0
          else
            if i < 1424 then
              if i < 1408 then
                ([57400, 58880, 60862, 61118, 65198, 65728, 65792, 65988, 67584, 69632, 69892, 70080, 71684, 71936, 72132, 76287] : List Nat).getD (i - 1392) 0
              else
                ([81920, 87039, 97243, 126462, 129020, 129535, 130868, 130943, 131015, 131064, 262144, 262416, 266752, 279056, 283412, 285590] : List Nat).getD (i - 1408) 0
            else
              if i < 1440 then
                ([319414, 327614, 524294, 526470, 568494, 786436, 841524, 917504, 1048580, 1048583, 1048771, 1048832, 1050624, 1050627, 1050752, 1050754] : List Nat).getD (i - 1424) 0
              else
                if i < 1456 then
                  ([1050759, 1051014, 1051079, 1052672, 1052673, 1054854, 1055104, 1092782, 1103668, 1105846, 1114112, 1114567, 1116359, 1116611, 1116615, 1120263] : List Nat).getD (i - 1440) 0
                else
                  ([1120451, 1120455, 1120705, 1120767, 1122247, 1137095, 1178111, 1179591, 1179651, 1399767, 1441793, 1966080, 1968263, 2038215, 2097151, 2097152] : List Nat).getD (i - 1456) 0
        else
          if i < 1552 then
            if i < 1504 then
              if i < 1488 then
                ([2113552, 2179536, 2220536, 2490384, 3234263, 3538944, 3539455, 3611095, 3670015, 4196494, 4238510, 6291656, 6422536, 7471104, 7471177, 7471615] : List Nat).getD (i - 1472) 0
              else
                ([7543247, 7602175, 7733723, 8257743, 8388912, 8912932, 8915110, 9175040, 9175088, 9175478, 9177526, 9179444, 9196340, 9232310, 10224119, 10295799] : List Nat).getD (i - 1488) 0
            else
              if i < 1520 then
                ([12585134, 13107200, 13107240, 13109382, 13110446, 13375934, 13434814, 14156271, 14227951, 14680064, 14680120, 14737912, 14746104, 14762488, 15204862, 15467004] : List Nat).getD (i - 1504) 0
              else
                if i < 1536 then
                  ([15597568, 15599806, 15728639, 15729151, 15800775, 15800831, 16646599, 16646648, 16648326, 16648366, 16654335, 16690350, 16701236, 16705535, 16718279, 16777216] : List Nat).getD (i - 1520) 0
                else
                  ([16781824, 16794112, 16865792, 16907776, 17126160, 17170944, 17914823, 18219008, 18225799, 18226695, 18291655, 18350079, 18747911, 19267584, 19286678, 20318342] : List Nat).getD (i - 1536) 0
          else
            if i < 1584 then
              if i < 1568 then
                ([20337169, 20360366, 20371252, 20388295, 20402688, 20403153, 20403199, 24314059, 24597467, 33423360, 33428479, 33440767, 33512447, 33554431, 33556482, 33556614] : List Nat).getD (i - 1552) 0
              else
                ([33598638, 34675143, 37750922, 46663854, 50333696, 50462720, 51452359, 51511296, 51511297, 51513479, 51518983, 51583431, 51642367, 51780099, 52299783, 57805003] : List Nat).getD (i - 1568) 0
            else
              if i < 1600 then
                ([66980351, 67114496, 67634180, 67636358, 67895296, 67896832, 67901188, 67902982, 67903110, 67917588, 67952566, 68951559, 69017543, 76289844, 76338996, 100666368] : List Nat).getD (i - 1584) 0
              else
                if i < 1616 then
                  ([100666502, 101187584, 101188608, 101189766, 101190830, 101457798, 101515198, 102243335, 105385102, 113814702, 114040766, 117440512, 117442048, 117448326, 117505536, 117513728] : List Nat).getD (i - 1600) 0
                else
                  ([117530112, 117972486, 118234628, 118358016, 118361734, 118489087, 118496775, 118561223, 118562759, 119408774, 119409798, 119412743, 119414272, 119414663, 119414783, 119450798] : List Nat).getD (i - 1616) 0
      else
        if i < 1792 then
          if i < 1712 then
            if i < 1664 then
              if i < 1648 then
                ([119455407, 119461684, 119463735, 119471679, 119478727, 120473104, 121503744, 121527831, 121593815, 121634815, 125705935, 130555566, 131997359, 132128760, 134088703, 134089902] : List Nat).getD (i - 1632) 0
              else
                ([134094399, 134160383, 134176767, 134217727, 134291456, 138422410, 138422414, 140509184, 140517384, 140583368, 140599768, 140632568, 141629895, 148972024, 149021176, 167782530] : List Nat).getD (i - 1648) 0
            else
              if i < 1680 then
                ([167782534, 171968642, 171968646, 171976840, 171976878, 171977870, 172010666, 172031934, 172260250, 173025418, 174073994, 180923566, 184549376, 184557568, 184623104, 184629248] : List Nat).getD (i - 1664) 0
              else
                if i < 1696 then
                  ([184646144, 184679936, 185670087, 188754058, 189933707, 190971904, 190982282, 190982286, 191102975, 192022658, 192022662, 192028745, 192030731, 192030862, 192064686, 192075572] : List Nat).getD (i - 1680) 0
                else
                  ([192088259, 192092615, 192096256, 192096331, 192096715, 192096767, 192147195, 192282624, 192293002, 192358875, 192379871, 192413695, 200155192, 201195520, 201204223, 201205934] : List Nat).getD (i - 1696) 0
          else
            if i < 1744 then
              if i < 1728 then
                ([201269759, 201275903, 201292799, 201326591, 239643822, 247999662, 251739648, 251788800, 257834639, 258876936, 259915776, 259927182, 259931663, 259995209, 259997647, 260014047] : List Nat).getD (i - 1712) 0
              else
                ([260046847, 268304384, 268386303, 268435456, 268468224, 268488960, 268490548, 268751632, 269556167, 269588935, 276824320, 276868270, 276877604, 276879152, 276881207, 276881334] : List Nat).getD (i - 1728) 0
            else
              if i < 1760 then
                ([276884926, 276890048, 276922848, 276939184, 276945334, 276947448, 276955135, 277140276, 277141300, 277142454, 277664052, 277664564, 277665588, 277872640, 277907622, 277926196] : List Nat).getD (i - 1744) 0
              else
                if i < 1776 then
                  ([277928247, 277928375, 283238904, 295097137, 296993137, 335548416, 335582208, 335588526, 335598852, 335599408, 335601590, 335609518, 335616000, 335649792, 335674880, 335675391] : List Nat).getD (i - 1760) 0
                else
                  ([335861524, 335861556, 335863702, 336385796, 336385812, 336385844, 336592896, 336628870, 336647940, 336649862, 343968928, 343987504, 343987508, 343988000, 343988004, 344250160] : List Nat).getD (i - 1776) 0
        else
          if i < 1872 then
            if i < 1824 then
              if i < 1808 then
                ([344461572, 344490016, 344491008, 344491040, 344492198, 344493092, 344493190, 344493220, 344495140, 344510772, 344511780, 344512260, 344512304, 344513974, 344514470, 344514486] : List Nat).getD (i - 1792) 0
              else
                ([344557028, 344562724, 344588287, 344719616, 344719668, 344723456, 344724996, 344740624, 344752160, 344753152, 344763566, 344772278, 344773424, 344774416, 344774454, 344774455] : List Nat).getD (i - 1808) 0
            else
              if i < 1840 then
                ([344774460, 344775094, 344776192, 344776326, 344776582, 344776624, 344776626, 344776631, 344776638, 344782652, 344785344, 344791040, 344840116, 344842164, 344848380, 344850228] : List Nat).getD (i - 1824) 0
              else
                if i < 1856 then
                  ([344905524, 345036592, 345038774, 345505792, 345539620, 345541798, 345770118, 345808551, 345823029, 345823031, 345825076, 345825204, 345890742, 345899007, 345954100, 345954101] : List Nat).getD (i - 1840) 0
                else
                  ([345956279, 346871604, 347002676, 348051252, 348687534, 348695726, 348968756, 348968764, 348970934, 348979134, 351065908, 351065916, 351196980, 351199166, 352190464, 352190975] : List Nat).getD (i - 1856) 0
          else
            if i < 1920 then
              if i < 1888 then
                ([352224767, 352247734, 352247742, 352247807, 352321535, 361551668, 361682740, 362731316, 362731319, 362733367, 362733495, 363782070, 364773376, 364828469, 364830646, 364904447] : List Nat).getD (i - 1872) 0
              else
                if i < 1904 then
                  ([367974204, 369022772, 378055854, 378328884, 378330932, 378331070, 378339262, 379379511, 382241966, 385933056, 386006528, 386981639, 387899143, 394321712, 395106100, 395108150] : List Nat).getD (i - 1888) 0
                else
                  ([395108278, 395239350, 396156727, 396238343, 396271143, 396271271, 396287796, 396287926, 396361727, 397334324, 398382900, 398384951, 399302590, 400482239, 401528636, 402577204] : List Nat).getD (i - 1904) 0
            else
              if i < 1936 then
                ([402579263, 402579390, 402697390, 402718720, 402759680, 402760128, 402765824, 402776568, 402782656, 402783744, 402784255, 403701760, 403744902, 404742151, 411041792, 411082784] : List Nat).getD (i - 1920) 0
              else
                if i < 1952 then
                  ([411084966, 411095348, 411099440, 411164704, 411165104, 411165168, 411171124, 412162503, 412219895, 415277056, 415277096, 415279238, 415279276, 415280296, 415283630, 415284911] : List Nat).getD (i - 1936) 0
                else
                  ([415289652, 415291830, 415295934, 415299758, 415301566, 415302080, 415359464, 415367167, 415803566, 415804590, 416284672, 416327854, 416331951, 416414191, 417333504, 417333752] : List Nat).getD (i - 1952) 0
    else
      if i < 2304 then
        if i < 2128 then
          if i < 2048 then
            if i < 2000 then
              if i < 1984 then
                ([417337604, 417339782, 417366048, 417374208, 417374712, 417376430, 417377454, 417386804, 417388340, 417388982, 417390904, 417392830, 417398784, 417404928, 417439976, 417448368] : List Nat).getD (i - 1968) 0
              else
                ([417456184, 417456639, 417458168, 417462783, 417464312, 417723384, 417980926, 418243068, 418374136, 418431408, 418505215, 418507256, 418507259, 418509304, 418511353, 418512895] : List Nat).getD (i - 1984) 0
            else
              if i < 2016 then
                ([418636283, 418898425, 419299328, 419340799, 419422712, 419428863, 419430399, 419557888, 434238456, 434627576, 435552256, 435606320, 435675640, 435682303, 435683327, 436204543] : List Nat).getD (i - 2000) 0
              else
                if i < 2032 then
                  ([440445066, 448800906, 448833710, 448834734, 448850362, 449357998, 450898058, 466790571, 467794424, 467919352, 468844544, 468887722, 468953323, 468967928, 468967929, 468974079] : List Nat).getD (i - 2016) 0
                else
                  ([468975615, 469236731, 469756415, 469762048, 469804032, 469806214, 469817092, 469825024, 469885952, 469891012, 470882759, 470941639, 478716964, 478719142, 478798884, 478937088] : List Nat).getD (i - 2032) 0
          else
            if i < 2080 then
              if i < 2064 then
                ([479000372, 479002550, 479066100, 479067956, 479068086, 480040756, 480116727, 482389160, 482389166, 482410158, 482869248, 482871430, 482912430, 482981356, 483131392, 483174574] : List Nat).getD (i - 2048) 0
              else
                ([483260412, 484031983, 484235060, 484311039, 484442112, 484497156, 484497200, 484566520, 484569592, 484571640, 484966400, 485000228, 485002406, 485089784, 485094908, 485095420] : List Nat).getD (i - 2064) 0
            else
              if i < 2096 then
                ([485230726, 485287480, 485291836, 485298628, 485353464, 485356028, 485357056, 485357364, 485357560, 485359615, 485562823, 485614072, 485621759, 486145535, 486321326, 486342590] : List Nat).getD (i - 2080) 0
              else
                if i < 2112 then
                  ([486400504, 486406655, 486408190, 486463284, 486537215, 503240500, 503314429, 503357440, 503358464, 503359622, 503360516, 503360642, 503360644, 503360680, 503364868, 503364998] : List Nat).getD (i - 2096) 0
                else
                  ([503371524, 503373702, 503377286, 503381638, 503381950, 503388160, 503426048, 503426496, 503442886, 503446528, 503447551, 503884806, 503884934, 503884974, 504365056, 504409088] : List Nat).getD (i - 2112) 0
        else
          if i < 2208 then
            if i < 2160 then
              if i < 2144 then
                ([504409222, 507521162, 507554958, 507554990, 507575946, 508079246, 511749152, 511749280, 511749286, 511765808, 511765942, 512229376, 512231558, 512273408, 512273542, 512273582] : List Nat).getD (i - 2128) 0
              else
                ([512343332, 512355636, 512491520, 512535552, 512535686, 512556990, 512622388, 513595188, 513671159, 515901568, 515943594, 515943596, 515947944, 515947948, 515954480, 515956656] : List Nat).getD (i - 2144) 0
            else
              if i < 2176 then
                ([515960248, 515964584, 515964862, 516013544, 516423684, 516425728, 516425856, 516425858, 516425902, 516426118, 516426758, 516426886, 516426926, 516428036, 516429958, 516430214] : List Nat).getD (i - 2160) 0
              else
                if i < 2192 then
                  ([516434062, 516434094, 516435086, 516456480, 516457472, 516458662, 516459654, 516464640, 516465708, 516466822, 516466858, 516467752, 516467758, 516467850, 516467902, 516468158] : List Nat).getD (i - 2176) 0
                else
                  ([516468223, 516468398, 516471983, 516472494, 516477236, 516478724, 516478768, 516478772, 516479414, 516480646, 516480902, 516480950, 516484286, 516484782, 516488895, 516489664] : List Nat).getD (i - 2192) 0
          else
            if i < 2256 then
              if i < 2224 then
                ([516495360, 516537838, 516537839, 516550126, 516550142, 516688006, 516696202, 516730024, 516730046, 516730286, 516730542, 516734126, 516734398, 516734894, 516734910, 516735280] : List Nat).getD (i - 2208) 0
              else
                if i < 2240 then
                  ([516740608, 516741558, 516742964, 516742966, 516743046, 516743092, 516743102, 516746414, 516746938, 516747198, 516749116, 516749758, 516751038, 516751156, 516751238, 516751286] : List Nat).getD (i - 2224) 0
                else
                  ([516751288, 516861102, 516992168, 517474438, 517516463, 517516718, 517516783, 517520558, 517533118, 517537454, 517579240, 517582063, 517582318, 517585391, 517585920, 517602799] : List Nat).getD (i - 2240) 0
            else
              if i < 2272 then
                ([517603327, 517647535, 517783215, 517791670, 517909678, 517996544, 518040576, 518040710, 518040744, 518126072, 518127096, 518523014, 518565054, 518565294, 518565374, 518569390] : List Nat).getD (i - 2256) 0
              else
                if i < 2288 then
                  ([518579256, 518581422, 518586030, 518588870, 518630638, 518630894, 518645240, 518646784, 518647288, 518647292, 518651903, 518696110, 518840246, 518844094, 518914044, 518958254] : List Nat).getD (i - 2272) 0
                else
                  ([519117255, 519168504, 519175679, 519623988, 519692792, 519698943, 519744686, 519744751, 519875758, 519886644, 519963135, 520017716, 520076799, 520089087, 520093695, 520097792] : List Nat).getD (i - 2288) 0
      else
        if i < 2464 then
          if i < 2384 then
            if i < 2336 then
              if i < 2320 then
                ([520098052, 520100230, 520101376, 520127488, 520134656, 520137862, 520137902, 520148740, 520148788, 520150918, 520154758, 520156672, 520158848, 520159232, 520159680, 520169472] : List Nat).getD (i - 2304) 0
              else
                ([520180224, 520203264, 520218112, 520224263, 520224312, 520224448, 520224710, 520224711, 520224760, 520486672, 520748550, 521010692, 521141760, 521191047, 521199104, 521272833] : List Nat).getD (i - 2320) 0
            else
              if i < 2352 then
                ([521272839, 521272960, 521273027, 521273088, 521273281, 521273343, 521403907, 521666049, 522059776, 522108423, 522108551, 522190336, 522190791, 522190847, 522321408, 522714640] : List Nat).getD (i - 2336) 0
              else
                if i < 2368 then
                  ([523632640, 523687696, 523763200, 523763671, 523763711, 524298378, 526515712, 526515720, 526515784, 526516168, 526646792, 527564800, 527608970, 527674571, 527695360, 527695433] : List Nat).getD (i - 2352) 0
                else
                  ([527695823, 527695871, 527957979, 528481999, 528482304, 528535860, 528537392, 528612896, 528613120, 528613296, 528613312, 528613360, 529006592, 529040420, 529042598, 529137152] : List Nat).getD (i - 2368) 0
          else
            if i < 2416 then
              if i < 2400 then
                ([529137444, 529137460, 529270918, 529327664, 529332020, 529340676, 529391920, 529397556, 529399344, 529399556, 529399600, 529399807, 529603015, 529661440, 529661943, 530186215] : List Nat).getD (i - 2384) 0
              else
                ([530317312, 530361510, 530382774, 530447872, 530448310, 530448327, 530503476, 530505527, 532600628, 532676608, 532719790, 532720808, 532725416, 532807616, 532807656, 533203078] : List Nat).getD (i - 2400) 0
            else
              if i < 2432 then
                ([533245614, 533249198, 533249454, 533259816, 533261486, 533261758, 533331496, 533331967, 533376174, 533511854, 533520310, 533524158, 533585846, 533594038, 533638318, 533797319] : List Nat).getD (i - 2416) 0
              else
                if i < 2448 then
                  ([533855744, 533856239, 534298287, 534304548, 534380032, 534380487, 534424750, 534429359, 534555822, 534566708, 534648967, 534650375, 534650503, 534686895, 534690991, 534691759] : List Nat).getD (i - 2432) 0
                else
                  ([534699831, 534699959, 534707887, 534707903, 534773759, 534775936, 534775942, 534831030, 534832696, 534834872, 534896640, 534898680, 534901240, 534903232, 534904376, 534904520] : List Nat).getD (i - 2448) 0
        else
          if i < 2544 then
            if i < 2496 then
              if i < 2480 then
                ([534904576, 534904828, 534904831, 535298048, 535353140, 535359166, 535421432, 535428608, 535429112, 535429116, 535490238, 535560192, 535604396, 535604398, 535617460, 535617462] : List Nat).getD (i - 2464) 0
              else
                ([535625660, 535683576, 535690752, 535691256, 535693446, 535735486, 535735982, 535735998, 535748534, 535748664, 535750144, 535750456, 535750655, 535751870, 535752366, 535752376] : List Nat).getD (i - 2480) 0
            else
              if i < 2512 then
                ([535752378, 535752638, 535754296, 535756351, 535756478, 535756479, 535814648, 535820284, 535821824, 535822140, 535822328, 535866542, 535877428, 535953408, 536084475, 536215552] : List Nat).getD (i - 2496) 0
              else
                if i < 2528 then
                  ([536346617, 536346624, 536477695, 536521903, 536591855, 536604159, 536608495, 536608767, 536608768, 536739839, 536739847, 536739896, 536739972, 536740148, 536740295, 536740344] : List Nat).getD (i - 2512) 0
                else
                  ([536741376, 536742062, 536742278, 536742918, 536743046, 536743086, 536744324, 536745476, 536745991, 536746118, 536746119, 536747520, 536747655, 536748031, 536750222, 536750254] : List Nat).getD (i - 2528) 0
          else
            if i < 2592 then
              if i < 2560 then
                ([536751246, 536772608, 536772640, 536773632, 536774822, 536775814, 536781864, 536782982, 536783018, 536783908, 536784010, 536784038, 536784042, 536784044, 536784047, 536784062] : List Nat).getD (i - 2544) 0
              else
                if i < 2576 then
                  ([536784318, 536784558, 536788143, 536788654, 536788671, 536788991, 536793344, 536793904, 536794420, 536794896, 536794916, 536794933, 536794935, 536794940, 536795574, 536796806] : List Nat).getD (i - 2560) 0
                else
                  ([536796982, 536797062, 536797104, 536797111, 536797118, 536797240, 536798720, 536798783, 536798971, 536800446, 536800827, 536800942, 536800959, 536801279, 536802873, 536803327] : List Nat).getD (i - 2576) 0
            else
              if i < 2608 then
                ([536803774, 536805183, 536805254, 536805304, 536805375, 536805440, 536805504, 536805696, 536811648, 536812031, 536813511, 536816127, 536820175, 536826879, 536828887, 536837083] : List Nat).getD (i - 2592) 0
              else
                if i < 2624 then
                  ([536845799, 536846824, 536849919, 536852975, 536853504, 536853959, 536854255, 536862646, 536863024, 536863231, 536864252, 536864760, 536864767, 536865275, 536865792, 536866296] : List Nat).getD (i - 2608) 0
                else
                  ([536866559, 536866811, 536866815, 536867324, 536867833, 536868352, 536868856, 536870407, 536870436, 536870456, 536870463, 536870603, 536870651, 536870655, 536870660, 536870704] : List Nat).getD (i - 2624) 0

def w2_0 := unpackStates codebook 20 [206040796876180995,6486027935720604507,3105841225925340,5981624742359326979,240696719006762709,13980749955918203088,1321545485504413698,341752416117327038,11169867171470312192,1067703162110724,407860234896286226,15209504040403665664,9]

def w3_0 := unpackStates codebook 96 [288233694467168260,16295733192592561672,288267767366483969,2234911335450280891,217469286784633601,288235590278382592,6296597511104848935,1009932263708834052,846366574119772,793663858416967187,14637265810592502528,7089812604681584643,1369097731288998400,27665993182676183,1369171712414870562,2450066095521814786,2887652168965511939,798010172735953158,1369096891450813702,206140842384056834,653866418222469888,2451298678628214568,12183081736373230347,492325104638942211,7211107452666123008,635028439356801122,11102217928547958787,2765280652581125,794062191048388627,12327296709055157382,793104207074888449,12183181521902044149,8070879372172266242,3556448572956313378,206060593288905717,12183109102998875398,1376463390064061956,1610893468386591914,817971457831022114,568302376215319296,3106506962633474,349612811980238867,1369106388513652747,3235944325644716,794624750159833363,294422873208729856,6269891473179673100,2743536666752122628,4545389592313872,3113898536473363,9368708795267862788,204194719621383941,288232055602610187,6269891473179673108,2459528359701743108,0]

def w3_1 := unpackStates codebook 85 [1374442380635274500,398291490278866978,794609941000684290,1369106393486263296,5981568672165103111,16069969439404261387,816000372711314179,16006451820613534136,13916781463038220036,12835829460257363713,1369578141195130625,15641941726314562337,6269856936210400004,216672042450264354,2459535918576636759,312720558897955256,1163638444632768987,5983317978556601088,2451338243330998283,2743540781567596320,1370434604885016592,3101293129696033,221541697660765715,2459528362790618036,110094099318645248,1158269576486916864,6278020302983135622,816074041449455891,2455327112838910720,288242827323114496,279509049970657471,294422873202756359,3314661501977707603,1370474332769223172,1814428463831320261,6278039196846440979,1158289518515597574,1369112171602273070,776336813769223,477949106070754070,216733687731586563,11314196948783924419,505169535050647301,2455412969015803938,3532606628669167104,2469119403911684654,3315514641421378048,1172066398640411489,794232254455873926,0]

def w4_0 := unpackStates codebook 96 [1441155548895746053,288725177859248905,2522033547309484883,131213553079165459,529973917253635,7062245648634243604,1441154483587322880,27586897064977422,298082047607570708,2892155808288824075,802513772364372230,3187490954702086,118522955612576276,9591255013003302,1369558366527623203,2522033547545673762,3187703587801875,2306444442264077332,225499939523142502,2522017582356767590,1153420833210434716,126437240696152832,334712230241579520,1441153556066533387,4545531393823497,145687575605154595,1442840779257282563,1298760877658744066,4545468629913635,2383558715910657030,6991278852015261187,360622243299992099,2529650808729131787,148059939529229089,360305571117924441,1378945979658798536,3197384628961283,170612318844077091,7062245648634225408,2306419240732930560,797175617004053248,1441155260923778048,149766677893088465,1378945924346347552,4505806403010571,293859888604743444,3636660006813698899,1370207700451360,493895469343026,477402858655794,880859138762275,349348929545066305,2522019097011748867,12971232392802140614,9625124853199363,146670453127185187,32]

def w4_1 := unpackStates codebook 96 [3752624402945613573,1441155321614573570,16285899160459268610,2383536700394766337,216751378717343747,846628312581376,18164143211420723717,221530788175483649,221598957898445312,2522019119972815872,919273662185475,148103138996388643,4505807191539801,1163656036897392916,149744756367758336,776285861187652,4542177023803939,2555798384948479278,13259462768982495234,2522033392134591489,4505837640876819,16286425912378069795,849930307764225,360291277331992581,149767051555245095,3627371332063483651,654243516828047136,6269857528932664066,3615899046310511124,216737459600691758,2748040246263550976,10521816250770980880,145263078265729282,216740180143702050,846641260135680,76003767040016916,1441259642075218788,250526009311560284,5044633015570539264,3099673602765312,3608509214349167636,216744442596426498,153966826388460544,230246832435888558,216789694037045760,1441155187913659392,158492402171119610,846630397149187,8364310420852428564,216740778989323010,1441155187912479744,347643586520678853,3121531026670338,19784762554278947,2522019550011065138,27586897064952769,230246995644663346,3603950905456869632,1163]

def w4_2 := unpackStates codebook 96 [3602883872343461381,11595450166673442,226907314186338851,2883186669406724864,11246614182376838144,244330261289042433,899402155827968,9062174886605844,237080081615495459,899401686065920,5044633015570538004,1441155187942495232,262356668577350056,216738927858418434,12183362904865575936,3121599410799107,3176163651532624902,926158495024643,2522019304615313955,7211417491468192515,2449961517886472962,3332952075930763267,2522019473357280833,4685432475798077510,432349322666721582,432348878886671937,11178778712979145236,2522019318082831108,25111896390828732,927038632494371,216994267623801891,3252443368855970560,230246833092499718,2529052880494342656,4691414905914393442,19741826859548934,30438253931675910,529978078150918,3602939290272972338,3602885062854443715,3602885075739345581,4715340289357733120,4685503941557944991,353604060047279277,266893452162225473,25833648646]

def w4_3 := unpackStates codebook 96 [4684817861145923077,2552768535652942177,1067776215090315,9045707933754118,270800943600706310,432349026307145731,2883170202449813780,666310321440256,1441205756868037908,216757808199303692,153966822427988992,146670453152415814,846636051070979,16650933735214276628,145138919300858370,2522018193792565251,9381560987489928450,5044646295557439489,145108132975292928,4685432475245346819,216745638728368597,360291277375673344,12683543938477394857,132580585301476356,221530789635097092,1946401670080496896,3627439609140610068,1946401294199226785,216757838314342676,289580598681470491,145243179717427970,360305571117946627,11098306556457125107,164121901705332995,373235832038096899,4684227410500256142,1441155187914511387,649350698118611465,146652697787892482,1441155189075869699,854840626028479234,218709012177224450,1441155188096898048,7209440568756732594,2522027926154903555,3175539905593840,793382452160331555,2547701482648969984,120475533796835339,16290645799470301195,12322970168246076423,1441164006038440705,113174931055119813,3157947719549864,793999278183482659,3134707835806464,1441155187962352650,358902585723651322,794609339967998727,47367984128]

def w4_4 := unpackStates codebook 96 [1441164005534990597,253084487017763852,5342113885688365067,2522027898121158726,430123794952967,804855989603122,2522027893706558484,1441259642075228425,570008818257494467,477101894041340677,429931361468419,145521549423741746,18164143210616782851,886356696039937,148002047580111651,11548178043371523,17011221705404569876,148021838788887047,854328119394307,852271835596835,506636352649954083,3103945015951363,1446781427621819668,121115754170614483,206042032303911424,514254812559647488,11967290213471879558,374102234394395137,1442265734120997254,244358763363500494,3602883009113887744,846632494301218,16867106552492859954,504882631234748941,846683849359400,3680566808387516948,13259444077256170263,201839939561005825,3602883009608420119,111221098979393647,16074472983198105603,846774277969667,10237807865839389972,148213153812120078,3103945133391875,9877519930059427348,182980725120107778,628538106940851717,3602882846200627211,2522123973551044619,850584500454986,5220697656132131,123852503036307762,3603363981773169473,6287336379877799970,1946048934946382130,13259580417150923314,2387754117274936065,1463884547]

def w4_5 := unpackStates codebook 96 [12259672435439436037,1946401414458311425,1413291507473659939,110112172537164288,4684857698444587613,2547642120615953553,2547642457321573184,1946031141036952327,1946866907141056547,336119717224325913,734769652133206555,175943880344810075,1054146306348548166,216737501929276162,1441155188129010789,1055553152947981989,799109499326563074,123920458058965760,9089108619831571250,654147859400294403,2522027985326834270,793060295253361817,11106721153349591808,3097896073300740,14052123791162299171,899402162250500,217228463600519715,116569123322536704,2522019127831494667,16657972946060640702,3602956882465141252,230246538468786284,7296113150539153784,8881384012870968385,14862162393873627201,3602890534648758531,529081540083827,3602917300040354610,1370206693818400,493895469343026,5269074469317170,514786190291762,3602924996621624114,3602881382067471530,848557275873714,10025992714560175651,846547231187457,122260539254307]

def w4_6 := unpackStates codebook 96 [2387752296794095877,2522051190905176067,216641324391269593,1378945923820167936,2522019118369144866,216919500833097967,17447789394279670528,3098012037415681,1311932122923811,476303283291698,1873542675706161187,148239543919708963,846686902812675,3752624402425885204,1448755145987530754,1677331376501821115,5342113597556457483,5058105752433131523,8881491269998817792,2319916904917005106,983113721786880,880859137910307,145205989512577827,1441229164904710147,1065123302156144320,216740680205075202,1441155188131697664,1067938051923250897,216752061868409602,1441155188132615168,324562638430408414,216752109113049858,2522027984800846848,145108451138208514,11457758884931314432,18069375302107137,3602887094373975858,3602881360592634263,1074411996809598464,504972237472793858,1076382301199413760,216752160652657410,153966826390230016,846688228238595,18164143210010740500,148334100091175438,846690543468547,802485205964400916,753406370387456,6560345129101247523,3134733420780579,1441163996955022382,11602000602707940892,216752916566901510,9373145509388882944,216992004615045892,3103945368279558]

def w4_7 := unpackStates codebook 96 [4045077192203698437,2522019098186154073,804855983645191,1447344476868646450,217169089978827364,235351565081584384,243795812789199616,4685504047636033792,4696763303312171822,2522019120008336406,216753019647557635,6422977876740150272,7944637815904731206,15348270979306515491,850584251810049,1395274788180202502,506888140443815871,2522019383716610051,12475815406470196231,2528208542050026241,4696691474867552364,1454099742720463894,11169512016119595454,854265287410436,11595449676987939,11595449677089315,186937867493803299,862846632068803,1220232506998161443,2522113656186142723,236477474584769029,11106721119205860187,863782934938385,12403762819575687971,221152620666225409,13052276158231749376,3602987746680898321,230246538468786284,9625654167683328,3602887175978360882,13124333745650925609,3602987484687893265,3602890513175282065,285206010559332460,3628495781042098497,1284409192667569449,2522019166838521859,1814392802886889005,15877760551653404195,10403916997660377090,3]

def w4_8 := unpackStates codebook 96 [3602881361398071557,14141608774124787456,5053883220035707652,2523704665500233216,4696691676142475116,10390367310664901398,18028472301035585539,15362341362954534930,12552095195576008710,13272671136357941267,10466669609106931731,4686747757750403348,3608672208669589806,123904164969459301,435330953224405254,4710016657602255666,1610936293110133360,498564078309027378,2534963682570628417,2534963786875273331,3332951913106636832,1312967979182371,1454099742635201582,16286465495568221054,514254796478414849,226048597049933913,9575654585806336,882907891900692,13048104877209367086,216876556981831425,1471839298475261992,121882115301902085,9665596739501097631,2529340914474223105,16501201280073859463,3562449774686450180,11471258699900781797,446539170806110722,2523637850247807341,432822903017701809,2522019118757188634,1441153556634675203,2883186669539141639,1803172833124889200,6557253302839814435,1905077726896872241,7145010]

def w4_9 := unpackStates codebook 96 [221830895413035269,3314693456536273808,2904280997501905187,2529059306437089542,1875197466393515526,435172494959576611,338338888085283693,846709852930569,3187501449545006,360291277465842181,12971774314629629135,182401282517108996,6486864638167417415,794703210521561860,3102108875359488,1441155189393634565,507879835507556947,1441163997701472267,794094871270590228,293859923017798656,4683755729155263288,4621537689902916443,514254831056257035,654158841178685451,3104020445004546,12331700217636848148,846263763337985,12696310634242049827,882908024930305,1441155209386857494,432357809180051205,3133608323909396,360291423494441989,13404119934708089340,129765461872550913,289780709021909513,852130437008133,1441153560174948869,15348852470315417994,1441189294805877506,649026342188945415,1369659422896301314,2668103510578757635,846662639158528,1441163996928772101,361544733455222530,216738837664104838,1441153603158021120,794624835874653990,2522028242510152960,360325435776569382,1163656036818815236,279526642677916416,3162552259316485,119629150477617955,2522019118352389891,2546539320741135137,6278025727461819095,487851483911881507,13186985227360154112,9045789991314179,95868268786263]

def w4_10 := unpackStates codebook 96 [1599360652365923333,13916987107691275026,3630775480712563201,10746437229111023959,1299853307054459393,13980619101420922388,2599732571984297986,794047081506020099,1441189285674423296,216972278850848033,883281550058240,734745557483598423,1299886777449198098,14273052953253358100,2466867672815108865,1946437946886795776,268256863111819873,9660287257759719971,3102469711462401,12764074399176655636,816021284991404545,1441155260923253760,130907854671577477,216741045277295362,806707296176641024,793516442439197440,144604556650291712,865322262593539,226344364453265940,217470356161114624,128109597882000128,2522033390243479555,3602884809451382019,2529052825246237077,1469017972760772640,4507048487159078,1873500898475380770,365658062289314068,14073894917046306,3113967255954017,158757385096463124,1299854883055340064,149744700533982981,360328665591972644,515121197798085406,360325383969832976,15061444541734388646,16214366046452384257,882907887895043,5982194277286220822,3314652774603637762,367612930142891269,360291277283264154,2522019098418872765,4905266111437603652,852277925838851,1442840743615005189,11595449676987940]

def w4_11 := unpackStates codebook 66 [2522019105064878597,919342044875141,3314652776163903267,17227394487601700116,9226059329592239361,180145939640493314,9229001550417035267,1801480683204707074,217602224642079764,1803169533105406357,441391671691887139,13916987090511405842,268252319182882305,122198730274346275,4505323051422214,445516960039715,2696538059670822947,409320073375982336,441391353866560256,221822099169547282,256746011114866373,3314704301492941312,435198904381613332,729605237610259225,2739615834126356998,18312767508123402757,433195573051392769,218165208955822874,1448476841400867334,1879696642303986179,2549325474107144453,433256101673566242,2315714450428335122,1446218444366418438,433283533847790343,442217005559518226,433195493863264790,1298728862582441234,361335830591378181,361695517492839040,121917259592602883,7043643908297222]

def w5_0 := unpackStates codebook 96 [846662624990726,216775314536285988,5044598936678313472,144568343549133312,5836668424350334979,216813952019153509,154248300158985216,648805233080532995,648805091343598338,648801981787276034,296960051900318466,216740190595580691,77975165669090304,73173624110121481,72488628366017033,216860133194662404,8885883552697754624,216813952011828787,14269143046955344896,14341150076326969605,13980862106137329925,1383449579286191873,216740136792424451,2594076693345932544,846842997446404,2468536040781101137,226924906380407552,2594076692521362432,846778572407305,145244339322357254,846641151410179,216775314536270116,216740150767846912,216740134590350848,9009416263697920,73687160464810291,216737085334225666,846628312585472,298363488520251925,658651592639120147,432348944970810131,298363544069548821,2594091141615849474,4505953270497801,3674954896783643910,144400893947675411,7350721233657593859,894550643140919844,846710456713986,146688045335315492,2594076693364998147,241226408683307606,1526246409937040128,12615989944067032305,157384094450320388,846641369513987,216775314536270116,288955045285791232,1370222209909392130,216737550450360323,1968354525056345088,216641393110655298,154248300156494848,145247483541716995,216740150717513731,0]

def w5_1 := unpackStates codebook 96 [846641211967494,419420830813061668,288765928508948996,145246525763620866,1514898337577566211,15282120923470365939,112050130525488133,289062796648448516,144925532792816386,848834521726979,12836384850831402020,793860744012760066,2594076692516578304,144578237090698252,3613012814583758851,2594085493733851906,143028870638076800,216739984688808706,2594076701109789696,9642717026058662,3168792561725732,18240704403676037668,145168674834285057,3674949490204475395,216738571644568322,2594076692537222144,195101741329548255,216738644659012354,2594076692522411008,182998317330989705,216737549442351874,1671679896851850240,3674949410312355851,793961963507614084,9598015278178513664,3674949747900156673,3674940913152426852,962291717833664,125593914890624563,5062609352061550595,492864684179968,22802708590756674,5871375607774930257,4781504498219680184,529150260609139,1968354650683875906,493964188819778,514854909768514,4755846569947947842,4755802886942753962,5836668957628563890,17164062750893880187,4755804669102523137,225517531711012975,12264146348808032512,769]

def w5_2 := unpackStates codebook 96 [846374912460806,216919569554608947,17452292993907045120,3098012305851137,1312000842400563,476372002768450,1873542744425637939,216860133328685875,10242311947582525696,144568341485519365,983184507469827,9521735525087090724,144637610718069251,3674949489499832323,4755908968088339300,8305336252346990595,4755836674345419264,2752543812255678505,230528019367919619,4755804514502836264,15070170266530414624,216813952011796994,2594076692538926080,261811310809973149,216739606731686658,2594076692551246848,262374260763395007,216739739875672834,15142227856511083520,145143386066846210,846636437995523,3396840031863223076,216739611026653954,3180673834086245376,432349292864865795,2595762249354456657,131169692889908075,3674940605411295235,902918089933463,850614833654082,197088558841039411,3674940605881057283,3674940887382623051,217239527436255979,27640730288468736,3676626447300972806,529978345521260,4755808667968747074,4755804244152419216,4755804149663138738,4755805133210649286,10254980709781511680,16740166432348066050,4]

def w5_3 := unpackStates codebook 96 [132011776995821574,337014635033144913,450928308528773954,3705707632714273121,3676626292679508083,2595762412175360032,886361091474302,226312478397637638,1514898497311090742,154248300156159154,145247625275637763,216740150767845379,846641212167424,1513212783313916437,158212026706035802,145243068314947587,865325064454147,1513212781988534805,109251873572329220,1153486125906526995,2594076692520707072,167517193611904213,794096984582651907,3151200509965056,9954081089314209060,1163619907364131585,11613041865274112,2455362296990702643,10462706372226528000,4755841902174015489,3674939036503377061,3680003983811346469,4509261004734480,2594091192300864307,880863868879652,230528152040055826,9625541405704226,2892721788809842739,2594076693883327744,10418091716715522,150032759707030293,432349081805993252,432418132903396132,846641150743814,846709869746438,146688045335315492,1514898337577566211,145264177777345650,288523769763332883,288523774058300162,648802600262566658,145284175195276034,846676450679555,145280670451766308,2594076693683765251,288953945097765634,216740190595580674,77975165669090304,144611222439527772,849930073931779]

def w5_4 := unpackStates codebook 96 [846639036182534,164139493891377444,2594078893092896771,919412291077378,2234835475321848627,145256571340849668,1514898337577566211,269096674855618817,145280670451764225,2594076692643577859,145372020161381122,4506906820673539,846641150745606,846641150412806,846641150746118,1513212781941956358,300356889946031146,216749094062788610,298363488233071616,9080142043284226,216745782290882867,154248300159312896,145244146352128003,846642090934275,154248300156185109,145243175689519107,846641369513987,1513212781988720661,17948251902873698775,315275063710581761,145243179984093954,847019108532227,793534034490821668,2594076692516185088,144673894601785906,4755804513965965315,2594076693314666507,143310345614787022,846843600700162,14926055077931221028,216863430035046913,2594076692519330816,1658490145248248261,158470426017857547,266927338418208838,4755805378024033873,11613042353766434,880927857387059,216860131502588723,2594076692517233664,216793061290869257,2594076692518020096,216830444686213679,5418674790431073280,6427481107216924675,18577580444811267,1526246411303145821,870602115884778146,221523160313561714,158212026924217088,216740620092310291,13002482688]

def w5_5 := unpackStates codebook 96 [2594076694488030982,4507117205787394,8580764733794300181,218145460593033732,2594076693883000064,145110400718017384,846652376350723,2608428622090404388,1383449523974766595,3674954894582939651,218050967017554376,2307869409680896768,2684708335231644416,4755819082159243776,1167276866696905112,369616334218199051,230246543955001347,18577395759129600,3674940676107736346,865324593319939,14341156660746331142,16142589927275168002,16070532333236912394,154248300156158210,4757490070104048459,17800043246966407837,154248300156158214,288523817008365571,288523821302940418,88672288576111362,216740134761005826,216740134591596032,216740134591661568,216740134591727104,216740134591792640,846629243717120,1513212781938333973,252241161601823233,846835010765570,3685070408014594596,216737841500128002,158470459518886912,9079767596924931,3674940758533613890,2594117379571057441,216793061290869257,154248300158985216,3674940917447394101,294147948839712259,10418091716715522,846641150749446,846641150749702,984071513878022,74023546598393651,75132953830819586,73445203482182914,852340555087618,849931095698950,849931095362054,275910374585271091,72888915023036929,216737076744291074,2594076693765362944,167235718635193492,846641118838787]

def w5_6 := unpackStates codebook 96 [2594076692641299206,366801477123048353,2594076693834760203,5693152461418791907,3674940611249766403,3674940853022884664,850141531800460,2972938842564207170,234243255771345664,251976179304706816,218199182099886848,237902430469436160,19494342469300992,743405101414107458,2594076706015024721,2883153838624408865,2594076705979241728,75135152856302341,1226056641515029762,288534942231757313,846663212073730,899400562180644,846662625063686,788699481867813412,788980956840199169,789262431816909825,212801679513486337,149784270079134721,2594076692559691779,846778572407326,648802982515065094,292175136210027266,432348871956366082,1513212855006603782,1014717303960634002,846778572407300,4755804513779127558,3674940601099550754,846929500046099,900500073960996,230528019951920150,849930308824576,5914633698623517205,1371632049752052484,849934184349699,900500077417252,2594076765538817307,1513212988079932691,1382346700421010206,217583150941864709,365640425056634368,146649578836721667,145303781335498755,145303776621101059,846662626246659,1513227075643321094,216775314536268814,846662626248192,2752543867080306498,2594076693683765251,235369155654714626,1493644032]

def w5_7 := unpackStates codebook 96 [3681130127707679494,218145817430458371,1513227075644953856,4324058174916266244,3674940328268464144,1154331117522452496,4558575477404416,150026231423835669,417434013301654021,129203611648721412,276696499226806529,648822911112709177,648805250257388290,145304168268038914,13259443944130150403,2594076692521362433,365691060523041289,4509106598903811,1379227454685721365,10954186974948229893,2594085502863015937,1175160381409268560,217636232362472192,3674955171590324856,2596888204707631111,217616595500926246,374643207827563520,218199182618525699,360874052837126912,850004445364240,216745632064079366,216740374959883776,1513212782072370432,369616227376890372,146649587292438531,3337448811778998275,2522019098520353030,648822938191004418,3314652633473483522,122448239067831617,648822911112709134,846929500046082,852130118732038,3101739499096582,11545988800090118,2595222375066896676,648804047649768197,846778577519362,2883715538785207854,294141363581690880,75302274328757506,145256554244014596,432348871956386051,3603452611897067073,2522870168284168605,144550745054773737,8152363057625113347,22802780391670530,164138407247925027,216737506475921667,230528353873166883,776023552]

def w5_8 := unpackStates codebook 96 [11602984592629895429,658651458426765570,288524560037315330,144404961030046466,432348885092926268,3674940615977665497,435160327735214855,432348871419562897,432348871419562899,432348871419562900,432348884270910358,3757128002052558375,432348871956366082,6291839854145962261,2601676650862813250,2324450392383095305,158791469335917312,2594076693683772163,3314652843323114498,145264376654732098,847548232696581,1317587885020612403,6287326463072337986,2320218119832996418,1518287032934470154,158775053918601737,433255968798804483,2320218050055709714,2599139948974313990,433283602567267079,446720605186892818,1298728863107715606,846662625052678,846641150795270,846641150795526,2594076692564293894,145256571440464642,1513212783114846211,3603184266667754592,846835010765570,119103497617683236,3121531295105794,19705666436549171,4790512124231156546,9079767596925043,3674941136490735938,3674940737058767654,847109888681987,658651458421496868,846847895667458,157384094450337572,3674940822138388483,4755860593871684427,288942950657885696,145244172121539330,847160892784643,2594675917787910948,230528020575879171,37]

def w5_9 := unpackStates codebook 96 [5865375577615382790,846929255088402,437418710928594194,432348871419562912,432348871419562913,154248300156161642,216745632319537155,294191928247985152,1945558556602481666,432349120495426369,544659603716047652,846709852930564,216745631998674438,216740134604047872,216748930544829952,16151034176576168960,216787563732730371,10670441489244496896,145264177777345538,12611787598814253059,1010495187905806596,149784270079134721,3674940912366256131,658651459495151106,846847895667458,168361618542053156,2595762249354444803,432422749085063426,1086825810607735603,154248566410510852,10310153519843639299,296416240270967809,432348871956366082,230246543868038421,226031003418895360,846641537287680,870609047928373795,217582510639612420,899400562324224,1447087392523618897,217582510639612420,899400562324224,4689679124230376017,846778572407300,2594076692561466630,288993527516365570,216745645204046594,5126222288776340480,846753406386946,152036069892822820,2594076694237413379,216870027104813612,5342395070892352512,3674940616799683330,743375427216605959,640639401009940049,4770156443522498563,3]

def w5_10 := unpackStates codebook 96 [3674940830726229510,908415648072065,5045495032682024243,923808810877440,5046057982635401267,938102462038528,233398830836656691,17380235399867806464,3674940883087655681,894121996911234,241280130184490547,5836736585382900480,16430032036519366922,17524016596254729,4755802912712565570,411870459051769867,5865464742461587712,455148977185771863,10327055560013327953,193462482477404418,115493909626520913,15226956016953493073,217582395034321155,3752956789910614528,216676577482835202,360929075663155712,230246543955001347,1519491011855405312,900500073939486,846723091419398,1514898337577047302,168345151587156524,455145051064894213,432348872595281489,882933607105828,218675279522320646,2595762248431699456,905052789146434,10170260455633331206,241229707318657794,900525797552896,432348893434237190,4405652932595460644,432349151129632771,241262563718016292,0]

def w5_11 := unpackStates codebook 96 [5838353981310635526,14080345960227862,2783976931873030,17507549419942662,3152325608944390,411853991791899398,6287638723264972288,3337455675202224646,1896418212578399825,181922004130235729,3332949405363065425,105278711179384401,216787563732730372,3602883009089180928,3602883009812103171,846825885335555,218199182094434852,108721909935584000,217582558236393728,18295879962407680,216740145666364166,1513212794840552704,152036070027237124,3674940615979958275,852340555055561,1516024508033729331,839646478367655170,839927927624827905,337776569173213697,132581311150950657,146688161299432449,1299854749643112451,17944049582334083605,294141363581681921,217582447926379778,216740136019694086,2095581214529889307,4324023080923103748,230557705712107523,739289976633629440,433195495664468242,137084988138136338,146688161299432449,1299854749643112451,11098578148730929685,518758395046659075,5839568927334727683,2523704654156666134,112033733649235971,119087004943450675,366766382895006978,849929436397579,255916828977005092,4755802993296867331,3]

def w5_12 := unpackStates codebook 96 [9575655423446534,4755803136050864194,230528018931712016,2594076706015021568,360787303087670561,1513212795127332867,842742703111472386,213083154490393092,145264177777345612,3674940625389617925,849931431182339,217582373327472134,434034427056755968,3674940615977862106,5839479880579810055,2595762248194594070,356911396120035331,852340555087618,1513212782072472085,13552738666560422601,124153554524046347,288767028020576777,846663213843202,1513212781989185813,154248300156159900,145254050546333187,216745678373978115,846662674683136,1513212781989189141,15642408893660332790,854018169134778635,11169737506143011332,361044588808569347,3674940615979958275,4755886982150750983,1513253468232747520,9445455806398204896,157384094450321665,216740181168160771,846641199912192,154248300156190756,145254162215862275,216740162813886467,11174844647509992448,298363488265482243,2594117379571057410,1514898608128131842,16579157616153070565,190018699074339851,217635287197746956,16939445586343044096,193677873771774987,852340555056388,2596888418605466419,1514898608128131845,17371791150570603255,200996223166055435,216745782743859716,1946401680237860096,940992837426743588,15214003973119934473,565050779632135,126983697437133859,2522018024393998338,504900292140206062,7278384496158769155,145678843934568739,0]

def w5_13 := unpackStates codebook 96 [4683746919742112006,566038623895808,2522087259633764132,144569436702115475,4683746919665640448,153966820944061184,4683747203913615030,16573301801873519360,145254248117846278,216740181537259523,846662706599168,1513212781989198613,14633602577179216892,324298755639740674,146651422451041026,216745643175378947,1946401680205681920,902994815082432804,649535484791554564,145254892359910146,216740136809201667,846663217795355,3602883292523113749,4324023001618382851,216745782743876099,846641343960320,1513212781989237013,2095581214579756178,658747451360084484,164139611163984642,3674940886562897923,3337455513002442755,1513212782072494101,154277986970109134,146651731688686404,216745644752437251,846641345008896,2594076692557838869,291784087927207170,145254978259256066,216740184389386243,846662820435200,1513212782072494613,12904220320218746025,208033097583821836,652097346884272649,145255072748536578,145133348259692547,1409585485447171,11613041863229988,929306369001267,147701885367747379,145255107108274949,216740184926257155,846662656660736,2594076692557585173,157384094450320513,1514898337577566211,13624796260598025412,216775314536268807,288989054711956992,4755804513697529858,3674940822138388521,145255128583503875,216740184976588803,846641347695872,12193479499541]

def w5_14 := unpackStates codebook 96 [846641194008838,154248300156134948,145255145763373059,216740185043697667,1972609789728000,146688045368881444,216740185094029315,1409591301510400,4755806712718602773,720648509442883591,1463450063929892,846662658102534,1513212781989254165,658681145235604133,145255214482457346,216740185312133123,1946401680240678144,16793100575817468196,978617492308737,230246543867874340,3602883009050780672,3674940912366256131,8152752289852228354,658651459226698498,1963850926234010370,164139493891428131,279262759369179139,11323175376840033026,2594076898648850945,899400561984641,108721908895342116,424626237157888,230246543868004132,5342395072297837568,919200915128323,919342816428851,865531246304822051,846641737237250,157384094450321700,254211486441930755,432348871956366082,1513212781989256469,16146812051925503199,928046088009679884,147741467618772226,146651297896989445,846643299876867,1513212782072476437,16939445586343035386,931142312753497100,291868750322532868,360859467480302871,216740185664456195,846662641325312,10526319716967097892,17510596784127356676,216740185765117953,846641350710528,2522019098603800341,507782546260493058,2522019098605649923,361428155510031208,216740185932890115,846641359754496,1513212781989298453,12918721922]

def w5_15 := unpackStates codebook 96 [846662738837766,1513212781989298965,157947044403753548,2594076693348220931,17366727006138078980,2324420504812802306,714737533802070528,11613041845289472,880927857387059,642663446974210867,3674940605864280067,846663212083203,157384094450332708,3674940822138388483,4755860593871684427,450929520988521984,329630287505076853,846778572407300,846641360016646,1513212781989299477,153966825179449292,216740188197814275,846641210070272,974770959863185956,292039174624838148,158478989290111746,1513212781990772739,9949858964663700873,563254518192669709,216740284732736049,846641212101888,975896859770028580,1442826527162171908,846641737237250,652333741884244515,149747660079760130,1441155188036730887,978148633864177619,292052368764371460,146651748868555522,216740188466249731,846641361261824,2522019099643991573,145243115559584514,234753444349608764,216745782334542107,846641361392896,1441155187951376917,330193237476248987,846778572407300,846641361655046,1513212781989305877,16795330398317055391,146688161299432449,846774735536131,147953669525024337,846663012122627,4324058174698178340,3676629459566528003,4696691475134546756,433081421076841061,1513212782072614933,18308539873063666312,50465026]

def w5_16 := unpackStates codebook 96 [846641362370822,1513212782072625429,12615989944067359648,986311408188785677,649361761954365961,158197591622812418,1513212781990772739,154248300156158971,145256155080687619,216748960030982147,13048335508294607872,988281733025760269,292091951183102468,145256185145066242,846682960166915,2522019098603806997,146650228450132738,360855377263525891,846641233466627,1451285027283033109,3101941949270791,794096984581997604,3099240672481536,3185504229736499,720588254051239731,510916665198905636,3674940903742767115,121670149907415815,1585270586413367808,370421082353677604,2595762283325950727,1513221784173478663,298363522645033948,216643382284389125,568039592797090560,3604001293951238660,3101740085807877,518758394990625316,794045314093088771,2594076692551574528,794132323385410839,811210895849038848,518758395044049664,370432064521175043,14273314642104158979,358622210124218893,218145460593558788,3101739565389056,359185160077771300,218145460593558788,849931309356288,154248334566251029,146650494738105095,216740164005068803,846662655022336,1513212782072626453,298363488235029469,846663212073730,993911258279510564,289635642206519812,852130705443589,1513212803430213397,870602115968534504,4040894348127240700,4626041289571500043,518758430684676107,11]

def w5_17 := unpackStates codebook 96 [2596888182713483526,145103803648771377,3101729904394243,9746352551955334180,15781513985360265217,3674940603212496898,216739722695805699,6783546951649928192,3104020713440514,8801159584707433252,2600265848593580807,1585270586412828490,9521454050193803812,217205232726180612,12408261411268276992,846556089549571,140741070362641715,236495055580532275,12336203817248633600,3674940943217197825,984281950388652,326285573151184691,3674940611367206915,849511027049284,5046057982635452723,5837197628592570880,9642717007135323,4755803217655242818,3674940610712895529,216676577482834602,5058386819380228864,273878670292093440,114632883332334080,424694960701952,5861153723513996098,5849702041849496469,4690025138774672335,2388033715418047589,238974132732035847,108407448503005952,2594085510913723141,6414572826862486000,5198403015382597643,3099871775034115,191724041743335204,216923779224308483,230528018923860736,797193209326469160,4972858103340675840,13120417278857510923,505005690687981828,144623169093042179,3674940783601123331,846122297852674]

def w5_18 := unpackStates codebook 96 [865354331717894,216813952012321587,230246543951799296,149746624995676416,3674940603128610819,846663212075779,899400562311716,146341789773661777,360866090319872773,144843071838027779,154248300763217923,846259736806149,720579457957693235,2748321685571759652,12336203874124694277,3674940625389617921,217581987258040323,2594076705404888064,143044353945436933,3101808805282562,146688045335335460,2594085501856382979,166672768816185733,15214285488462692355,360721332390003202,848707048439811,264361078274900787,4049580504149852163,3674940606652809219,848471644963644,8647828277278278963,9642736593469521,4755803217655242818,5202502001828692009,11975915848070266883,846259736806153,941400996925747,938102462023475,217210940133952819,327990916944179968,4755881754324451840,5839568947335207680,360831283926992617,2594076706015019011,2451386617513051425,2594076705403773952,192253061271061304,811211054732476419,3152300022444800,2594085492906206233,3099677898244871,849931210986762,147999853018874675,280071450470122245,849931682185986]

def w5_19 := unpackStates codebook 96 [984071555514630,720579457957693235,2594076694402956309,216745782290874884,374643207205692416,230246543955001347,849931309815040,1513212781989318677,15209781854539482620,288716450485699085,846663212083461,505005690688318500,1379251575191699459,3099553947452167,1441155209392160021,278683316738198996,852340555056386,148010848135152435,360866141859480325,218145329597710339,849931310601472,1513212794840668949,16002696863899848156,347081736078885901,290459176415725314,1513212782508507906,16146812051975704031,680629583481209357,216642282772759298,900500073952000,18308539907440059414,571134718029267461,216744451186361090,849939697767680,720579457957693235,154248300239890468,852143590343431,852271936045875,1513212794873835285,17299733556582682082,1000666632001356295,148025141618738434,504972168770093831,216745635894067203,846641266496768,1513212782072529173,18236482279025739392,145280670451773699,2594076692643577859,292143628329943810,361419934942626562,1513212803432054795,17587963932767815667,573387617354580487,148029539665249538,144674925746062085,2594085503416664067,191177584327459332,4755802881627717637,4755804513781439243,846639541780491,510916665198921508,3674949413784256523,216738837932542727,5342395105302422528,3674940625389617925,12322451208706588675,847539637060355]

def w5_20 := unpackStates codebook 96 [848462234255622,3168792561709107,210036415839536435,811210896976314371,121669757760975616,216642492622914048,9165669679542055680,204688383350538243,3674940611350429699,919410764350599,191740534283601971,12540047762718326787,112944034607136769,5837215220778615296,4755836674345419355,4755803002906870192,811211060081067442,14569989232403297024,847445147779841,121090315129040179,230552196359591424,4755802865467916695,10759476643383739011,1608070490384912643,504946471997541171,2594076714604953603,794624904594130721,2594076713996395520,2883156039207750405,397747343506223872,218145460593033737,216902866452223232,850141533848064,4755838873366552898,4755803136050856353,4755804512222117899,2468535558758137890,9626267251061504,3536733228483421194,167235718635192829,2594076692643577859,360714735320761623,2594076693834760203,5693152461418987966,204125433397116931,3674940610679341059,906216624817068,847543932029762,217209840622320691,234750137304691456,16231540359157535096,1]

def w5_21 := unpackStates codebook 96 [4755838611410190598,11691907589859311648,3168793203441665,218887695366309939,239028330374902528,811210895793074944,218199182099886848,938102462562816,217449534157180211,5639069700349702912,19494341222547968,12416735335558433090,1608074145399722244,217622093225790259,217616595500941824,16006919022911366144,2883153838624408833,3152299865227776,849931211773210,148030639344452403,16717928623985656581,3674940616799683331,3674940625389618047,146650447494119427,31316290236973101,5126222324206407746,852130705441538,289218928071148339,658651493854872322,852130705441538,8575413432226939699,846641737237250,360890502612125988,230528018931712003,292148026280050704,504974866009555714,218145340200910851,11264513835013376,505005690687981860,4576167449460781,1519401938024663874,518758395046659006,17299744538783580163,1004607281675174413,146359381502657794,360866257823597319,217582415950184451,849931312370944,1513212781989328661,17876194308919526791,1006859081488859661,146779394944467460,846263212048387,3674949674030270259,145256455729446915,216791841471004675,12918727680]

def w5_22 := unpackStates codebook 96 [852130180563206,469241876592133924,146364879060797186,109778561530856197,849931187524864,1007422032062907684,148051529897805058,504972194539897605,576202367763087363,146507815572408066,1513211155235996421,2972938716986869381,849931312895232,1513212794840677909,5918855823190384435,846663212073730,794096984582002468,794659934540083968,109251916332741376,794042580647021317,5774740669529793536,794042688021201666,4049580504146650112,204406908457713667,3674940602794049539,848329911042876,217636232140932915,16231547673486840184,9079767596924929,3674982659379024962,3674940870202753864,3674941140785693521,847350658499416,938102462023475,237902430464110643,19494342469300992,1004137584188226,13209368869975640386,139088316762575107,850086301008645,4040612873150734628,849930510139395,230528053197931812,10742612333117505576,166672768816191234,3674940933807538179,847543932027704,9165670016534906163,230528018931712003,216740142144358912,154248300156494848,4683755720833762053,846641198208256,793534034491015716,504975458715058432,217582416134733827,846662656726272]

def w5_23 := unpackStates codebook 96 [919200420200710,2594076692557594133,846778572407305,2594076692645483782,235315434172383815,1045984300769686272,292318450578293252,145257061318394626,3121532068233219,30401715551562547,2324420504812782402,886425418023424,11262516646846771,116007272873881892,846663212073730,164139493891388452,2594076693281112067,927107345757442,5838354250403808051,846662637131054,2594076692557890581,289355266741436937,432348871956366082,1513212803430123285,9229283024368175237,5188749303153297665,518758396324937731,18577644869320707,846641242838294,216774215024642340,849931322070272,1513212794840713749,154248300161139381,3674940904562492165,846259736806208,720579457957693235,614201488977503780,649027510419523330,923598961246978,852340555071539,148208760429478707,5693115791289877253,2468535558724583427,239028330375426816,518758394990703360,10093985134990786563,138227303359775246,231937734452380951,234243255766954752,251976179304706816,900500073952000,846641276327178,614764438930721060,145954761223636738,216745898607117063,154248300160558080,1526157337465717572,154248300156486866,145246130629640195,2594076692643577859,649307885985071874,770]

def w5_24 := unpackStates codebook 96 [919200357810438,2594076692557891861,649281497605538313,846929500046082,2594076692557892117,292340440810848777,361419965007397634,1513212803432054795,5188749303153297780,3674940611316875267,3674940625389618001,514560447790204163,146657860607019779,10886607687158792195,900500073939460,846662637196566,218199182098825764,18577359250862848,852130194527510,399999031692165939,145956960246892290,145250490018431751,11174838063310503939,616453288790983694,146524308246824194,850086301008645,2594076693832567061,4324058174698357130,3674940610276687875,3674940877937164293,852340555057583,793483611692073779,849931323315456,3674940615978160149,146650408839413763,3674940903742767107,4755804535958537024,15210087505823203339,900500073939460,852130245186838,1513212803430257173,2468535558721374355,217582072595354880,4337810880298361856,3674940610293465091,4755804788506071301,3674940636096823307,1516024238304133895,10670434905093181085,900500073808392,846662635820298,4035827798680868644,3674940609723039747,3674940625389617925,8942814097152081923,2594076692735788053,1659897520131801563,158470426454065163,5865183150216446050,4755838873373983355,692191264]

def w5_25 := unpackStates codebook 96 [3674941135786344710,3674940737058767654,216739722695813123,2594076692736975872,1060074460725510864,216740783552725762,2594076692737106944,145206058229629511,846687373623299,9233505148935783716,148276994206007812,846661251497987,9305562742973719076,148308880043213316,846687977603075,6783546951645505060,4755806713506955804,4990551348257882119,720648508172026368,16871610125545476900,148325372717761038,846639105572867,12115808910452504356,3187703252981507,148480403857146419,3101738024566787,518758429406631204,846661419270155,814926132860163876,204406908373185280,3674949398887071755,3100129724730172,13115945565064251187,9746352550130614277,5836754693098962945,812955807929418331,4626041289530290944,9165669715236028427,12192088664946442251,3674949421482642178,3100554926492501,3182205694856499,793437496461182259,5278781728549974784,5837711100975530496,794045965082710282,2594085501614695424,808452208395747716,11613557259318016,3674949421482642242,794046098225889291,2594085501545358336,629980580481927357,815153203900320517,808452723686126336,3168793182679808,722739]

def w5_26 := unpackStates codebook 96 [720588041533784326,10098196311801038884,362751030854877711,3674949632475267083,3674949421482642181,794058008170201099,2594085501615088640,631387955231068048,216737850090064645,146582646790111744,846661637373955,8864001060537244708,10818772217770253092,983182438760962,3674955171588417075,146585945322488262,846690997501955,234750138093031460,2324420504812802424,11613041844240896,983182438675010,880927857387059,11262516648874803,16367206958690704676,148511190182724099,846691047833603,108423942301181988,518758558258626571,846691098165289,14493709513704579876,886425415516680,230528018844668708,846691131719691,12115808944862579748,148523284810629647,846691249160195,3180667249749896228,1946404420952136451,4755804513676895258,12764355831230824489,5044728827645985295,3674940603170235392,216753002734682918,2594076692753818624,4059471696724559257,7215892649070493699,5844264955183891205,2594076705456333870,183279792307701408,19705765824569861,216596313134020403,916993872311040,19711163994685491,3674940926037328706,216644691645629119,5058386819380294400,455156380354019331,5713]

def w5_27 := unpackStates codebook 96 [4755881484978749702,10903507169064256131,217584280771383555,900500073952000,2594076692754146314,234750138093207946,2594076705523246173,216877788110732395,916994509845248,720579457957693235,3157804343105105,3674949674032301363,2596888183232793351,218199182094435265,1608077884956815872,4337810880298335780,3674940610293465091,4755804788506071301,110129284353490978,852340555596288,362777419301520179,15646642000561897475,119629218744304904,3674940632590392067,218672191087248357,203844074248155904,3674940662655163139,218682086691901409,16299371489346269952,861893417763599,1145377755380048947,3674940662755819523,220653511040503783,18244926528560640768,862572022596367,1191258176583927603,3674940665490505731,218042170924535947,17956696152418824960,848561839276808,143608313266868019,3674940633060147203,220848124598617003,9958303214210134784,862765296124675,139386188616216371,3674940635392180227,220880010435824009,186955893474538240,9642718909300739,220882209458995522,5706905165974221568,4755927933813618691,541196322]

def w5_28 := unpackStates codebook 96 [3674982715247296774,220884408482335114,13777355698006930176,862851195470608,688543868178711347,204125433782992899,1208146675324026883,3674940666614579203,220905299203264717,10534763966516769536,3674939440230302473,220907498226517150,15290565173020144384,862932799849232,1213776174720800563,3674940666849460227,218052066529186012,10678879154593477376,14281758990458159881,862975749522179,180200060239275059,4755804546212757507,3674940610243133474,220932786993959141,11111224718699082496,851770179846921,110129283712261171,2972938717014995712,8647828278745772800,32442197476442193,16375651333618803266,1218842724942348289,3674940667134672899,17019947766669050582,863035879064336,1220813049138573363,4755804513362968579,3674940667252113424,220948180156748022,126173359149691648,8885994938345669120,14718326670746460738,110129284353490950,17956696152425902848,863096008606480,1224472223835814963,3674940667470217219,221098813249749900,9381842461921456896,863688714093329,180481535216027187,1263597245601808492,3674940635778056195,201098]

def w5_29 := unpackStates codebook 96 [126104835459383558,218882197808169472,217209840624353792,11615627877098009344,848329911042825,272242377622862387,5062609352111882243,708545565210788352,492864684179968,5870445696280811330,1428011702377583565,22821292906574161,266927346489058641,140826556184492881,17388683820911991889,10471154960779923731,709670984220164612,32442190165393920,15799190522582689105,16451930921835298825,711359834080821761,9642717039247872,8655991059699033425,11475847299030122577,11619850009478037522,11619850068617723922,11836022778220380161,14285981048205606930,16880054395906162694,13133059505967464457,17528572780063358994,15294787364921147393,12700713979807399937,15943305711547734785,14718326540307922962,9241949466607616006,5836754693602279443,1413921375863325277,110129283990569472,122292366283063808,11687685465242212689,863727368798985,136322949220330035,123202]

def w5_30 := unpackStates codebook 96 [9573353287581958,1265849045412319027,5836668430877655043,3674940669936468468,17604854498491106120,9642717007135233,10606821724588613698,848737932935953,1268100845225485107,5836668427387994115,11903858253250704219,5836668691340591881,529150092837348,15294787423049884226,1269226745773555713,3674940614789758979,217538594599012774,5851020353797305088,140826548851834950,9079767596948305,863796088285506,9642717026036787,221139495180009267,11975915847040840448,863834742981393,4755838873366648883,2972938711874011168,12192088629403202304,848746522870545,1273167394806802995,3674940613917343747,217280209366487468,12552376599593169664,3674940887382622993,217448434645537207,11471512689024971520,863912052392708,697832542410226483,3674940614336774147,221166982970675644,13777355698103988992,863942117163793,5046057982635452723,492864684179968,22802708590756674,266927346489058641,274245696151976785,8305200682340866897,273384770185019904,0]

def w5_31 := unpackStates codebook 96 [4755838619997176070,11619850009478037536,14285980975509929985,15294787292879781894,2972938712125669377,122232707685499392,13921470886179910400,863950707098385,1279922910210930227,2468535560066760707,3674982659381019136,221174679552070084,14425874044580999936,847354953466627,1281330169130694963,3674940670859214851,217475922436231633,14569989232657576704,13489125447451017985,864028016509705,701773192083271731,3674940636314927107,221195570272997847,5562789977917174528,9079767596924931,531347584177218,864062376257858,1287804093595770163,3674940671261868035,216945957831640226,16947889835910247168,849523911951121,120808840153394483,1292307693863829507,3674940613950898179,218926178273266119,12844829100160856832,3674940623430025217,221230754645086710,9958303214095512320,855201858716420,855206153691714,1958277488120024883,17164090208671773465,9309812343602938626,851856079192850,864788225729090,27640622862206515,855223336587547,5640251658472688179,114632883332334080,424694960701952,4755803969274530114,2560]

def w5_32 := unpackStates codebook 96 [274438402974417158,30455468426252369,720577865381728522,13187440251914278707,17384457554037447425,16303593680982376451,1344960122996260873,1348056347227144704,1355093105966858752,256777746843320832,1360722605503496704,1363255880294482432,1364381780201456128,5330715844428288,5332914863796546,5335113886059842,1308702306137410,5339511932492354,5340611444254530,447784701590338,1281214515445314,2960168770503490,1041520980034882,1920030771216962,1310901329430082,5497841608001346,5500040630666818,1111889724804162,2964566817606978,2965666329235010,4755822712511808834,4755822729691665298,4755802865467918987,5512135320207779,804026469029442,805125980657986,1004137612839746,1926627840992578,5535225002377538,5538523538238530,2973362910638146,1282314027119682,5548419142890818,5556115724285762,5558314747543106,4755881754321207362,4755822940145062849,2762771272645]

def w5_33 := unpackStates codebook 96 [763210616176640262,10899274133204503121,5837948259779346442,1428558074650509834,764293629593272832,1432796777283656529,16812240759579468881,17028487671802646803,5842275173333291283,1437863327116104687,17821030218363827537,5842286168584114451,336733178277463211,13209361152172358225,5842291666299146499,5842293865322533130,1477551301248223908,10759403534702782033,5837674816982962435,1481491908643591300,1484306642304577105,17748990263755511633,5842470886704959747,274808654074545897,12777001221279228497,5839675928147611914,1968465842064871702,1431090261132380753,4758796624237552706,8881665487848212194,1964134278363762971,5862931366291767716,7156608283433652592,5844072996418984273,16956361907806294396,31805700]

def w5_34 := unpackStates codebook 96 [721125709111886086,11331641492072212049,344896020045498890,4756263012195768657,4758623533700350621,4760871841705887162,275090137322445578,5864620221302661457,413575821736870841,4757745535010576721,5837739435535434704,11979879183781417313,3680751792941383956,1278951234210264,5844265436221690122,4690810651300675850,16010870620403348323,3677752088100798473,5278782010691702306,5839659435579949568,7296137408529060106,1801444185432197698,1041520984465459,18577663102829890,4763472594979148059,4755881477851517450,3677752053237746176,14281586264055028496,3677752054076604422,531283327320532,2973839204734087946,15794995848886301440,1004031067095042,743405101414107458,3682537140340856401,1809051989158396295,270818552964035123,3674940625389617925,4070730791456997379,8885883552750829571,1945558556602468147,9575653395663441,437977907]

def w5_35 := unpackStates codebook 96 [849930776477958,848334206137425,933704415529011,720579457957693235,230528018895395876,9575653479549440,18172868934405531172,4755804845196182280,4337810879915687952,3674940635778056195,4755804063763814661,4755803131755889056,4756351312278388739,2468535552568328303,4755819082159243776,3674940609739817001,3674940870202753864,933704415510955,852340555077683,3674940960397070402,4755886982150751053,5278782010691685000,5839658336068321792,1167385624128672010,1873500760250255872,231991455958114596,217636232144630528,4784600831892672888,126454832851714082,477471517000192,915012717856819,941400996925747,3674972763774453555,14569989358019937109,3674940926037328641,21958565761844144,4755877356274090818,5839569043249561673,2320218068293992726,849943311157760,364733450319759155,849990354468867,11619850001538198052,230528018931712001,117430083823730761,2594085501617251328,184878236]

def w5_36 := unpackStates codebook 96 [849930105389318,518758451904520258,14854008466144690179,186920429875823887,3674940602794049570,4755803136050864645,3674974710250078599,2464420117788367619,849960725907968,12036127444487571251,217587454750753538,2594076705524753408,643491379364038893,217589980191525637,4755804526557471744,3674940625389617836,217597646708801539,548677822850048,17592186091745112356,360813691367261448,6355423513397100547,230528018931712003,1195745326439465038,217582034502025989,2594076705653597275,1201093308731163323,2883150313060041477,3674940602829448192,2594075246193551363,2884330162118525313,2594085501628523520,12548154468304357786,140236265674507014,3674949397544894467,2624754205927155715,2883204261591038524,12251237943775478272,846564679486217,1286115243734776371,3674982387725565955,794225846297760241,13849413326366323456,4755802882647795713,22931586361262091,11259562038399234129,811210889427550227,4763208623611986523,3674981423283962289,793941072786688483,121951233356346112,15578795542548853504,11262130955233282,2965676429902322227,3681981051309146624,3675489599083250054,9742159033113641001,1703937]

def w5_37 := unpackStates codebook 96 [17654112218708705542,5867435340818232065,775271171054699968,1905095319083965249,1801441711531820610,236478674524811827,2594117379791519784,2883245098091938641,3674940602824729600,11262516647362976,476372002768450,1873542744425637939,2883241801383152435,2594117378878809088,720648509455532530,11596549809458468,2594117378764579866,5621376385257505184,3674981283231105064,2901781610031547315,15794996948397929216,1004026772193282,743405101414107458,3682537140324079185,1881109583196324230,2904298435068932403,2601121255572904192,720588190062870569,849931222193517,148229650949079859,360866996557972229,217582418835865603,2594076692648629504,850141531813634,9642718909326673,5836668630355609395,7296115758894567707,9625126722232641,3602883021940035093,217582392898289667,146533104339857920,146664552166064903,216745634585444355,154248300157740032,218199711683707653,2596977311538688768,217622093058213246,849931222390016,2594076692960216085,217636232140799746,518758395028452096,3674940636113600515,4035790256539828227,12972130307]

def w5_38 := unpackStates codebook 96 [3099531899764998,216738717221847105,2594076692516643840,472073118412833487,216739602436719362,2594076692520641536,158791469333873360,2594076693683765251,216768872035058301,2594076692518020096,113755473060171475,216742969691079426,9737908307203400704,144638710229697027,846639122350083,3168792561719076,3099742322754867,216740787847695154,2594076692515660800,331617105034216632,216737403413463810,16295149364657202176,148500195066446339,846632210137091,166672768681778212,2594076694237413379,134303146360046564,216739619616588546,2972938716939297792,324861817212056320,216738932421821186,6207086199349847040,847054054097666,5836668630355608883,2594076692532896814,116570222827274634,216741895949255426,3674940615273096192,846122297852798,226924906372239411,13272952539770008320,846251146871554,880927857386547,217204343064171315,17164062617771455232,847423672943375,644633771811006003,3674940611232989187,216686473087488132,11471512688790811392,848458760061697,684603218503775539,3674940613883789315,217232930366490278,255072404046689024,3674940606199824387,849399357899586,143889788242672947,5706905166619541507,3674940600931778563,217273612296717253,0]

def w5_39 := unpackStates codebook 96 [846383469363462,271960902646098483,3674940609689485315,906216624817068,910614671342131,180481535215045939,3674940601971965955,217275811319972781,916994342073088,4755927935877211473,11613042353766434,915012717856819,217278010343248179,14497931638352065280,848338500977409,240998655207792691,235369155678384896,123342114943087360,7580402612108984323,17380235400864530435,847359248433921,237902430464100659,4842214037284467456,3674940605243523075,216996535366517484,1801512418768925440,211162307676644403,3674940601686753283,4683747332762633049,847281942057216,117149665455083827,3674940618816290819,4755927933808598019,15943305637660852335,198512426923196420,10487141934514688,17240342393354461250,13781577816942444546,12700713910618161170,10106640594458771457,14718326556648931332,256777747437846531,17524016371220992,778737700565570,1039321956196930,4755804338641718850,15727132855396073507,118010584171151362,45363447218688]

def w5_40 := unpackStates codebook 96 [4755813314050195718,4755804252742354647,4755808749573112541,5278781804533252763,181060977836179968,206675200722354688,114914358325363200,5836736585388016128,5837708903199081666,5861242939935248763,328851850223747716,743379495070835793,5868279395362364753,12560871761222521094,5837404336840790274,5841821153661899030,5837115167188518635,1896417114610270863,12632883834179078481,13930051809830392066,5837374650061050117,5843791060342474478,181921902280901834,14362267027392228177,5837198728136904970,342908006319589103,1896326886154396993,6287418984569601105,3675063956185112897,2464059435023076207,3114035975303680,806988935163609154,3602883024022411520,3099529908060163,850086302711874,818]

def w5_41 := unpackStates codebook 96 [3602883022460354822,4755813314337177603,2594117378801670656,11262447929787181,2162749358070565683,432348871956366082,1513212803430124565,230528018928501972,846686969927168,4755804535136630549,10598401487395815458,900500073939457,12471593281100588054,144905827130737166,14213641912681759495,852130245711108,1513212803430124821,12688047538188716186,1058650477203620366,145679883316692226,1513212804251779967,11391010845506013341,202685073026646536,5117382292561658439,432348871956366082,1667457774957048853,846968154753797,231991455958106660,217636232144630528,4755836674345419264,4626041256335835177,6355423513397100547,2324420370682281987,9079767078089472,333603922545650227,4755804512725434371,230528020106117152,20620242229264462,3681218850174206018,850086301663264,9079767072842020,938102462023475,900500073597491,13264508449339024394,1060902277017305614,146541900432868610,11535126034303156997,1061183751994147336,2018405471140119810,849931682185986,217237328413001523,230528018974192384,2181735677182476357,846723341615874,156539669520194596,2594076694539403267,221576881815002626,1203080125609030400,3]

def w5_42 := unpackStates codebook 96 [3674940830730617094,3674940616799683386,3674940960397067015,846392880792381,894121996927795,16069743970531520051,17524016596254724,4755839972879295554,352479238965821451,5839569044604207360,5841820822946074886,5837420829894312591,145205993831813401,4683819492508173061,852130246235392,1513212803430125077,11751298815695653026,622645738278945288,145961358293403394,216751933019390727,852130246497536,15214285488527973909,218224625430233602,534560657681625856,848457940336643,264642553251550515,3674940602794049539,216643592134001067,235369155681792768,518758395007283968,916994513829958,2972938842564207170,12480319005288706816,3681130046925308673,424694956267267,5849613249468859202,2388033715418047510,11262328272061191,1513212794840727061,16651215210241199807,4035827798680868610,518758395049869315,3674940611383984131,720579457957693886,2594076705409246741,148268133690901253,504973324116296453,217582419406290947,849931325871360,1513212803430125845,14345372201027505862,473745475598877198,1513212988079932674,374643207809663389,17092005023806849027,770]

def w5_43 := unpackStates codebook 96 [5836668424224047365,849931153708298,360867181241566002,217582419557285891,852130246628608,1513212794840730645,374643208212317090,9886245620014055427,855180383879940,145107037926196019,3674940625389617925,218933874854659210,623771681084879616,1513247141659870466,230246543918237073,5188711542103363840,17164062618801078275,3674940625389617923,504975630515175427,218145343187255299,852130246890752,504973341296165682,217582419725058051,852130194920704,1513212794840733205,11751298815662100183,218199182094434819,108721909935584000,148293422623506944,360867245666075397,217582372111319043,5261104864842691328,720648508188869120,3674940615977837589,5839479880579810055,849931327575318,3674940624567637013,504973345592573955,217582419909607427,849931327837440,1513212803430264085,16362984834042103983,1073005701015863822,2018638567605208322,849931682185986,19425290971449139,360855872593330242,1073850125948944387,1658351696927196418,849931682185986,144909439550358322,3674939616007553029,11115446861475874050,108721909939699714,505812886958916096,432418132020314624,4683746941920728401,9381560980242379520,360902621132029953,849931328492800,1513212803430264853,17083560774468767468,50659854]

def w5_44 := unpackStates codebook 96 [849931328684294,2594076692960170517,852340555056386,114632883352437555,1516024508035973632,12039529191813811951,360890502612144131,230528018931712003,4755812773957469325,217582393351277056,17443848744660444160,209440472467571214,852340555056386,19494341226726195,1516024508032125762,12976277914306873523,371023601773904392,217582420278706179,849931224290560,254223671378314035,3101821690184450,166672768681778212,3602883010768404483,2601395055510159363,131451167766151802,3674940601435095043,3674940835843015503,846345636152124,4755878455791453491,9079767596924931,3674982659379032898,3674940870202753864,3674940973281968977,852340555056111,217237328413021491,5562789977730396928,3674938954969448451,4755805386613739011,4755806327211557530,9386064870853575667,1945627608020549633,258483133370967121,371023622196762193,2594076705931132931,145108137272673029,10670434905848021765,9368387725004571141,217582420329037825,849931329475840,1513212794840742677,18308539873147094678,1080605525387051534,148478140409382146,504975686348309253,846639658237955,852130162873606,3101877289878323,3590627726598]

def w5_45 := unpackStates codebook 96 [3700554847449710854,794043710226432003,4045358412617556992,3178710195109899,793386918926300723,18577360375460608,2624761038470447758,720588189726673671,360714671265038854,794042580395753483,217582380013389312,1514898371990721792,230528018928501974,360868035940057495,235315303562936323,216733541666198784,900500076966656,432348871499584774,230528018934012949,3674940886562903552,132011777818230854,846635061292625,14345378785181180934,166656301726892552,216901977366528466,197088558844293888,230528020072562691,455147914973544502,1514898337575461653,11102780469354300824,899400566309382,1513212794840784917,203529497956800104,6197477640308261634,216733542373457923,4914271631335633664,230630273513095171,3682262255369727488,1875189624051729961,721460059498040612,9373426881337170438,209722144962314756,217169158692091138,403376757140566784,237096578584872706,3675014283259024896,3674940943217197896,847354953466631,19759323513204019,4990551348253766422,4045382903205478912,3194103357898755,432383168294028083,1873570012938307364,1585323238417433380,3337448811783263258,2607110320505947428,4696698342705135619,432348884318491950]

def w5_46 := unpackStates codebook 96 [5836668424308130053,849931189425414,1132396921101821476,148539713060537602,19705765572903685,12480319005346046982,432349099589632769,19759323518928164,218182715139371782,432348874559194624,235915707391629604,2600354921067972096,4762000536629805059,849938595802646,919200336581894,1520534706289050915,900500073939563,9305562743026557974,218148759228384002,900525800043264,5836668446260482310,884481155289350,5842929129409873418,1875189614883247470,361344691158911795,5838353980404924419,432348884266521878,1514898337626118421,12187917069156715266,280670145440056577,217582159056470019,485881884946412288,1608077537117929475,2604213081647669540,505169672489075198,1379251575191699459,2607021248034636612,332461529964548059,218149292308037635,17736301245404885760,361005006389970191,218199182735966211,5621392835036918528,364937959650116096,902727570030595,10890836396009046820,531347584255234,3674940625389627714,2596888148873053005,217636232144619173,360848875738837504,264344585603514371,217598376852979715,2594076714115933184,1195182333582708885,217169167885796101,231991455958119168,0]

def w5_47 := unpackStates codebook 96 [3674940853056569606,2324420504812782341,136024981549367808,923808813367808,933704415526963,852340555077683,3674940960397076802,13777355862257435469,849523911951106,11613041863011635,4755877356278514483,5839569043249561673,405645066811028246,1968354525861380869,230246543918336548,2594076714124518400,3314652843323114562,13557011355877541412,477471514494210,217210940133934899,230528018975240960,852141797542400,1203345107907095859,217598527176442629,2594076976069878784,230528018852872687,687120026343440438,919428548395011,1585365144418453299,216903013225202483,5702689625801426432,927107345744552,15272216541397811,188869992840872770,432348903734773329,12331988276767615012,365002830668564230,919232726695939,15358401011609862436,217472559577301762,15202975951881728,12115815494653822500,852340555056386,2596888418605466419,217636232144619925,3674940615985996800,4683784308136084269,2595762248172184576,5420121734009655527,230534604492308483,14285980979469353014,455147846254067714,17159847077308716580,216718294500181264,1536]

def w5_48 := unpackStates codebook 96 [3674940887500194054,927146607247363,15203166320804915,255619060199718978,10170382528247365635,5405024495188574978,7796575393937555459,3337455395981690368,12620218652919311908,218883232995738371,432348878015301120,14349600909829650980,1266643047475577603,3674940669986799619,221124102017192342,9642717030855424,4755803282079752258,3674940623279030313,221153788831139510,4914271631573201664,234750594553937923,14569989232407556955,864161160495875,1295685392943675699,6427508607506644995,4755804534082855686,3674940674046885922,432453535410623112,3910869600438441297,432786687534318080,432418132908061465,3681980774404527697,123571032454857152,12772771501267092127,14285981048591482898,488994603224137746,199075376361652736,1362129980387377664,266347896052924928,1407728926624793088,1409699251311231488,12484543925960524288,14285981052332802050,8665488648352956418,5572608503384728,434280988261151042,352688429286987842,9750577547221576017,5839668231564448020,1480084576189612703]

def w5_49 := unpackStates codebook 96 [184084647737688326,1480647526176589393,16596051244273143121,5842453294255460614,5838465301851734485,16447715431701152941,353621659028162049,432895603610655298,181342935170508354,188379353134809693,458032380823749126,16519608454013515073,188942384558391812,13548589174110437914,12921215806486958341,13353563569756131594,5839681425475653891,14074036634067489141,10030367392319222533,3676626640571858948,529084236958171,12321921149161321222,13201001612258464010,3098295775331841,3681980927192924226,4755804244152432160,117431217795761664,3676626153330902528,432347708278375952,2969617105160361011,11759749649095930624,1801442793858074113,199892532904470579,451025446545408512,806995355324855066,12840726836208115456,855016923856897,2595762248159470598,5424625359356363662,230528020307443715,5868279774341890102,2595762248176378886,694437250502952627,852162920054787,4621825714709249572,3681642611531]

def w5_50 := unpackStates codebook 96 [4755860594089918726,13485003519091109888,216642428298330884,5427158635505688064,18577580444811267,846263780528477,984217631654559,4900444314885227150,919203920216067,237380317109814067,432418132901180160,9737914891402210852,217280145042440964,852197464344064,5414452665009680420,3674940625389617988,3674940926037328725,5278782010691702275,1608077885409608192,2549390332374988067,218218028360468150,233398830843376384,13561182915922440960,3674940883087655686,894121996911234,1153822004680429875,1604470936846848,4755822085446574914,5836736585684615179,5849702053572137243,1896418212314042642,141389607483864401,432348882226387777,11539354742350454564,216921704251785988,847633390503424,341203746917033779,3674940610746449923,12120058536859271981,4755804888145855237,19759430841270283,5836736585385390854,16285917226401419526,14430096167897530369,489276078200848390,342064664517231104,81805824]

def w5_51 := unpackStates codebook 96 [1040151002349830,780936723737922,1005237095949122,496892795133034562,8093252884349232977,10254980709782039121,15371072390440571138,14362272490593341697,5839688022525694212,774426741913488062,5841834206233194065,450951848194490905,8453647176727331793,2320204830669499729,806995355990427136,847634699153408,3676626429265969971,848583062847520,3674940976766002182,3314652886876946435,16943674295195050276,900500073597442,2595762248140596234,14577347177056764912,4755860593871684355,13556967376053011968,217476957892248324,942293261747712,918246928679731,2595762248188372014,230528018839045066,432348869962238464,12692276246957295908,218070693902811907,432348882259936768,3252731427989081636,3687885428331089923,3681980811228808782,849527956903430,4755860593065206830,6423265566714233744,447514974486598,3152395688083522,243797019993322262,450973606192819712,855223084925230,3674939044896580614,435160533138670234,121041877075522]

def w5_52 := unpackStates codebook 96 [3681129760118931718,1603587158453914112,3687885621657103953,15132624931713450993,3681218848817807366,776474353207778,10391549462866572054,187534903569678339,114632883366740480,4755881754324451840,14497956162757008128,3674941213785128966,3314653664520306750,9674294965433451315,342048214750461962,1040473862963607,432349744086777922,335011391868297267,3676626156971558400,432350680392269859,18577355291472435,18172594043489825546,3676626165343387666,1919966446093235,17524357172176630534,432357148610396163,6701428813471565107,108705423977154129,205814290942330368,1926355867600384,206095853894107202,10462756937034565120,3676626429262611971,1338324795000536,4755812820141355782,1004973193366016,1585272442694533186,181060979017355827,3314672634699989504,707205120674099,14361820958503686,5838449908688946715,328835366379143726,4757495189959758086,4757494141985096876,10254980709781511690,3337450814557278466,433355199470605634,120145]

def w5_53 := unpackStates codebook 96 [4690038316584796422,188660847936079043,188942373512939241,450947112922908394,5837780369815327022,770486088078787535,343488627877786193,16591831563189398849,14146112101676094980,5841820822946070788,8957946538246164846,345177490622416209,15226963666290247249,414138771703218691,498564125816047697,12484266673749407553,5843990348566311428,8957969919796400508,734937772488530257,11047740353335615750,275025268134727937,7877206215666786641,10026144070298227009,720613478762938372,720611279739699718,720621175344349702,361345790939382278,1586955932183953411,17155624952658230805,3829771648639370497,926910381032197,15203166421276979,450929857831436354,218182715140223843,4757501051532477952,433195493847537158,3099544784082202,433195641688686658,2594076706266486042,5405766510197408444,18577580444811267,432380967945388550,25770002212]

def w5_54 := unpackStates codebook 96 [2595762249538797830,1519408804923047939,14273321191141081514,365659110261327105,1514898471547635203,10093980736941261479,134568129283163394,1514898608128131845,11596549809440053,216720360423822618,5405750018143630080,11262516646838770,18577580441596452,11539375659464598534,2897506863513864961,3674939155701510912,753384944959907,18577360377361178,429028998005254,3152411609346822,121935208265155230,2601110432490194432,2601117072021127208,2601398547014615081,4786488792611946507,11318385700051226,6701368559299209267,10895052096650216213,2596888307786852353,720620075563886670,291525638639469062,290367852526109954,852340555056386,10417894181757190,10417881330457350,10417894215299078,849931146097670,11318671853717360389,290382146178449921,852340555056386,852130605163014,245733160883758086,3677755795241704710,145254973714400061,145254995187467013,2594639513695290117,145245065223078661,5981910186590208804,145244051610796802,145255205640865060,1514063851249730309,794132185978963456,217582373418305024,216740163639576064,3674940749121852672,145249669428028675,145256008799748869,504971279443428101,179303966130438147,361247865351439109,1731071197015310825,360874035707708029,152562220617040745,313569691161330439,361513221380637442,432348892863135755,432348884276740498,432348884271107528,432348884271107529,154248334566231130,217582571121279751,0]

def w5_55 := unpackStates codebook 96 [2594085501536590342,360904886407333634,3101821154689027,4781504489876423204,13705298139370488240,3674940870202753794,3674940625389618001,217582034502680579,806707330548048896,1513212803431208192,900500073940226,218181589912265478,145243068095006208,504968088400560131,852276165279747,111469588956514084,144611089296196354,144622277785294083,217619748358193925,13404401499879318528,14773495640606639105,15294787297472545793,234243256408473601,218199182099886848,900500078539520,2594076706264454410,289780713417343749,9945199247236465922,2451367925815379201,150026210100192256,437412397277250311,846641164322801,852130132530182,514536270431781397,144636567141491971,217619748358193925,12972055935651750912,15710244509126362113,5851020353853326337,518758396442378243,18577683524026371,2594076705406460938,217582446217528069,398575189866184758,321732495500706308,371023601749525762,1513221591220355075,218182689420153602,217582384005386752,370423296376045605,360860382812045315,850077142024195,114069933956203812,846980508157440,2667031479479173668,846980586931712,2667031479479173668,849931222586624,2388033839936208149,794132297967207173,1379227454688076800,130895446594822661,360799342233125634,2594085502074486795,114009679239783685,850077132526848,40703438718229]

def w5_56 := unpackStates codebook 96 [849931108680710,3674940625389627714,4755886982150751053,1513253468232747520,5986691292627862497,1945558556602481666,1123389799106544932,13619427422595384578,226308234917642753,884161970258432,884016085734682,2594076692519407637,10418091716715522,518758395048912917,233063487206916099,136024981569352448,852340557562368,720579457957711155,1513212927983937813,7716073550461993354,2594563857745904932,216640083497845509,884045468930570,2604226275786876196,216733752087479972,481659760300471040,4337810879915687939,22931427481026563,9079767596948817,531347584177218,4755802886942763330,3674940904562491826,3674940943217197888,4755804535958537048,5562789979047002153,120808840794079235,3674940610310242307,4755812769662520835,1945627608020549701,3675399370365274705,217586329469976617,1379247220093690880,6269014198878143191,12259924098579167780,14340005626422428944,3674977991605093121,2666985880364318757,3674940602108027904,2667540008453285123,128110697443177216,3674940616799683388,4755886982150750983,10417901347801600,11034945145928843300,481361792620364553,218905309630964995,0]

def w5_57 := unpackStates codebook 96 [4755841902258029574,1153362667071603093,9063274968724224,3602883042122998802,221221958557180009,126156865287238400,22931573476360229,15871248061205475409,8665488714606182418,445585984389525,9048100230734387,801827444676674,450950401588472130,1299924087528764185,1297038484540884546,3680075391080448307,268245936273470992,445479158790465,122216322359727411,2594114081390858752,2667064619396563776,2594090990484005888,2666983255536108376,10470649257869824,240137814864311065,5558587631831547941,2666986155240596739,2594114080229696512,711906368671561475,3680003862446669861,4755802955662249509,5278782010691683251,1608077885409608192,6269028492831760435,1527283230427025715,13200720390034895461,2596888141930627077,1804254820178087461,1299906495508389924,2604792631901425700,10417894751994629,369616317335998515,849934217904131,230528018857067812,1875258974287298600,852276566567219,226334468633076762,910537715747328,230528020572873746,1299924087530979365,1181250]

def w5_58 := unpackStates codebook 96 [2599140072471200774,938038339306247,734669523373990930,1297040012720346386,1518276037346182677,18577372991390995,9742150210715583417,1878575003173257217,1513250169695624725,14345372360478228975,230528018843567361,2666977543312441384,9674295121964901376,2896658992598220801,1873499185303519637,2892757995383533875,1297038367990749440,222083929044354837,720620139890363941,649925811469709573,167502990104789629,849932472090627,226308269629506354,3602883022510232832,4755818811895316483,2522056486228857344,10418066550686569,1297054503914504995,202386122867742002,2594693535694652162,3675897191647412997,1518276162671879427,164105486290060577,505057496633709827,852276165279747,384847762040227620,3388395859887653277,217619739466605570,183523891640401957,850150725518085,432418132901168420,432348884271096070,433723265266111237,846615967564269,432349081805993267,217583004594322694,370421082323493888,434034427828372299,1513212781890109996,12178303051203020068,131190506301621505,2600004430560494341,186657492028424844,217582348034638597,217638585732641280,852340557562368,216644691645648179,197072109065941760,218148300170199813,230528020069557248,4782049873367269430,514542855188060678,393219]

def w5_59 := unpackStates codebook 62 [2595762249404776966,1519408804923047939,4905287586291057953,217582957669515267,10417895038582821,10417883410722581,432418132903396132,849933896894229,3892010578126505252,361035728391520768,217582906128737539,2522056486899941413,2667057889532716291,3252728141942694656,432828263322682917,2680505994456478482,18577360328720438,1298760946378228230,10750936742258460211,3901564261465718785,446446826626947328,446439130044310553,4905573459315139602,1297054298357629801,433305468278936882,2667015012572519203,18577368851546166,4755887200959403270,5634858554994196887,450929552713254400,452931918004298518,2595768832391324434,217603358410868021,2379618067024578048,1298780595534430981,439683730651812614,2896659158036448005,1536]

def w6_0 := unpackStates codebook 96 [216740134543021575,158751899783869440,145242432676954115,216745644869943299,5207005607139357696,235031618560131075,360860974835636992,360891602127945731,288523722535862275,75097773753697538,9828832408391451140,582653214709776641,5937258336436225025,3746998198996303987,846847291884041,1586113709985568006,77968581467570489,145255540547781647,150910169990168579,2666134286731837443,3963787796694567172,7305120083544834051,523262129109758802,6997293098732748803,7012497493403394314,8152922847560364866,2666134561406256386,916992748225033,230534603046453797,5914281704228352,216740134543223815,849931145385472,74314663893926722,292453690508509700,849931147739138,288519479107781442,504406740268418306,849931145381617,17800202649325601317,1585270376026408961,1451566467899329537,360855477103559938,135479631877832707,216993305553162752,234260847957394176,918092260000512,506092021094688010,849931145382606,217582373217947399,360855322581337856,507324560715153411,846641152066456,4827862120584708374,14989949898718184199,504406478309032202,849931145382609,217582373217948167,145242221920585472,217582373218680835,918092260000512,506092021094688010,849931145382611,216740134543001607,3840832921856]

def w6_1 := unpackStates codebook 96 [144568191295784967,3746998197251473411,288574617881150210,146652865576829698,3746998197570240515,523397638247351554,747908699988885507,371041193959980596,217582362935230467,4755804526547117312,432348884273266691,217582373217694215,506092021094688000,846641150559686,504406478309032214,846641150559687,504406478309032214,846641150558658,1585270376026431254,379146807453811713,22799520412925955,216740134543094279,216740134441784832,846642408396288,158470424806823973,849931147739139,72769012538278722,299260771291038212,216748931122463490,302867087860446208,846663480509186,145281795682927156,1585284675029435155,663155058049024287,288514905219269378,145242548640678658,216736905584508931,846641152458849,916992748225076,846641150227222,846641150222358,5908726018302093846,4827862105707446306,846663480509203,145281795682927156,850004965065491,288516064860439362,288516069155406594,145242372547019522,4593761448493059,216745851010360899,298651547410248704,4507185926112514,288513822887514178,288516073450373890,145242595885318914,145242195951484931,216740136440168451,1587062571373048576,1585270376026407347,1513212781988479632,27306379932926936,846641150202134,951106162760159509,879049659798192900,27306379936203522,416662292787]

def w6_2 := unpackStates codebook 96 [432348871370278919,1591181350539626065,1585270376026407585,1972858124683706663,3746998331365138514,216793130010345993,298651547410248704,72840541108175618,288574617780683268,145242643129959170,2667819842185461763,916992748225028,432348884273268321,72592051278971699,72575558504088068,72612941899432452,288617498734166532,216740255288525570,4755804526546789632,72593152776667139,189715328304087556,289014486856303108,145242982684033794,216740138303422467,846641199850752,2666134286595454501,11755802415239266691,213680189304079362,289015586367930884,145246367118263042,3674941750069428227,3746997141390754328,1968354860030165508,3747083950464567604,2667820112832103170,14638106176756385247,193976940934333442,289246483809763844,145244258289320706,216740145635065859,846641159415040,2666134286595433509,3754701367021798429,846847291884041,846641183073542,2666134286595455269,18024813096538997754,208050689769866242,289045273181880836,145243064288412418,216740142917156867,846641177634048,2594076692557658149,216749149545240589,216740353452229120,663185079836819968,3401343632563766018,158751900857008898,2667819843004530691,10674938504670348028,194539890887754754,288786887949353476,145243266151875330,216740136709586947,309663156362425088,145244060720825090,216740142950711299,846641164199168]

def w6_3 := unpackStates codebook 96 [216740138317842439,158470424807158784,846641538334723,216791807210686772,346817970561245440,846842996916740,2666134286595426341,11539629633125483262,215931989117764611,288682434344714756,2666134287383790338,133178345964831836,289017785391186436,216757774460125954,235031618472129536,3746998197251473419,6989590203681933058,145246268335804678,10098477752370003971,146705637521359873,14061645424456040451,216791807210685441,3746998197167465728,850210251281154,145242986979001154,846643048284163,2666134286595385893,1451566467815572353,3747007336787673604,218145529312510473,397764849792402176,145295122966446596,4827862120587853827,130082122529509379,216745851010351620,846641192183040,2666134286595372069,302626281944646775,849931950621442,16583661550754792259,306566931618595842,846663480509186,311352031942214196,846663480509186,2666134286595373861,158470424806818176,216740137883992067,3746998197168317696,846847291884041,846641214137606,2666134286595560997,13124896701959897806,320922155430839298,2666134287383790338,14205760612528816572,119104597129298945,217582579359089156,298781706343891456,144568410204996209,3746998197251473411,113491590269502135,216739602705154818,3746998197127492608,158809061519917776,3309225377795]

def w6_4 := unpackStates codebook 96 [846752869582855,10679160629320853556,216787632452207105,3746998197128279040,150646287195308936,794114576769744899,3168792696013568,9526239124714199348,145443621460705793,846643720355843,5995417016855528756,216740002137113346,3746998197129327616,216823916335923740,16443768152361808896,144639878460801539,846639140175875,11630634049088564,145384248268817219,846636455821315,168379210728110644,846634878763011,11399736569700125236,145693210600210945,849750726541315,216607376969793091,2757047409792008960,4827862110757388291,884295111737769,865603414073667,203861550468147779,4827862110790942723,217271481992938470,11476016288385680128,846302954914561,271415544878761283,13493628922310623235,4827862383667970818,216943827527861382,3982026508444058368,9314288468547010563,848570697646849,128426256709708099,4827862115891216387,906285344293771,910683390818883,125892981919223107,4827862114867806211,850210251277291,5908849509204583777,11630634540859426,915081437333571,217278079062724931,14502435237979439872,848338769412865,241016247393837123,218216774285083392,12913623808]

def w6_5 := unpackStates codebook 96 [937892075603975,911782902458691,192321076422897987,4827862115337568259,847449711182669,216878956341838659,17096508623362474752,5908726204042576642,4827862119011784960,216645859876733678,187254526847828736,4827862105808109571,217768461248692640,8309704283323056896,446753915490816,5908725740437774930,2328924117593489847,826085420847616,752418140827474,1280183722160210,5908782436925557842,17461018972932539096,11696411194118242307,5643573298908495873,9941784186147328,802995675696466,5908724512077137234,3186385390534696,779905931859794,733726443232594,11264065932915381586,16019866837132115970,10975835257211846658,22799488486866945,267226840945705569,9539018053004655457,6990048833240850690,8097856276356203446,6990341304045602401,6995885735075185592,7022625925525365089,7020655532740510105,1728877]

def w6_6 := unpackStates codebook 96 [16861480312067131399,6990635972428783876,6991207718526738812,141125645729071749,115511413654493537,14150596913166190177,6990120301463232773,5865183170601748207,7024596284717355387,4783756707616936217,8017252256678151388,114351515691515915,4827894268383347200,2972966193184377616,349085153589150464,4755804528630300675,3099529909108739,846143774392402,916992748234292,916992748233012,1873587605124354868,228896331341694260,811492529709187112,849932976462336,360852690290344770,2164301777913118723,846723610051330,156557261706239028,846121479176195,917280460575555,231727573162559043,217653824330547968,233416423023002368,228912823399564032,4593761443332864,5908727050402807378,6001134654324771,459660049155948625,8962473737666506337,144558446338972001,849931953045507,218145435443790658,25770017536]

def w6_7 := unpackStates codebook 96 [849931866802183,846723358393154,2667819842183898374,918092262998572,459648649892602886,3748683752743305765,217638654552572691,917216036078080,4193983750112490502,3748683753841492811,5405784128102793869,23081180073230339,3746998511488360710,911718578389767,3257235027620213766,6427769166610052611,432467623775961091,4827918457737580611,4829547801849757758,4829547741720215563,435250673144437504,1612621135828049233,8962473739210003041,181939596584715617,5838383939182472785,145257671153828398,233344972384239637,1513232577493538048,147515977893085720,216873188552873219,2666134287922177280,916992748225107,154529775703174181,3746998471975175460,3752061791741412115,960092696806149,2667031480047447348,5983619588834048,146671553839504209,5914281988068611,145254286477559558,298644963211804675,915081437316354,288523765485142850,72769008126067970,149785369590956556,217582373821219591,217173625490661632,239045922561475328,918092260000512,3746998210014360586,217582514934580518,1536]

def w6_8 := unpackStates codebook 96 [217582373217949959,360906999647635200,849931147739139,846641152077831,1585270376026428438,4113475322618446139,145281769963389953,747879027112411909,849931145443606,3674940603131232534,217582751778341634,4827862120585241856,4827862375078036296,3749809653748335367,360906054638961413,849931416174595,4827862409437776722,4827862130264900433,217582567095402499,2666134299449959680,108127073037583442,144624420873504002,217582854857556741,849931107312896,2666134299446723877,366819069309094148,3746998198442655755,906285344313090,217503478946413635,136340541406528256,5908724778365219937,11630634540859426,256215896136280643,4630544855964254211,6359927113025519619,6143754329670221827,235031619734536195,20637834416357454,258219250850398290,849930779629153,369633819076404788,2666174972840640515,916992748225033,2172142408245064741,144581539920021250,216737467837973253,2666134299449697536,3819656115944489558,926910649467653,15203235040287043,3748790875130232914,852344950489928,455433152337490950,850077140915734,501033155747317044,234750143545607169,360855322601260800,15710536820276264963,504406478309032202,846641152066491]

def w6_9 := unpackStates codebook 96 [217582373217483527,782226656911115008,13548798016936346625,2666134286596571395,239045922557067780,75115365939757568,3035152370503057924,84185207342760961,288530633020604932,288554826577543938,217582373821219586,916992748372736,5836668424265072918,846641159415040,947163309550083365,2666134561406255620,216791807210685464,3746998197164975360,852409274533122,216740216633819970,523261994674041856,306566931622789123,216740401317413634,3746998197248337152,216761244173140510,7508626491653764096,846813804364546,1387953123139256884,3982026509522239491,4827862105539674115,4827862121674965818,846487638508360,911782902433603,235105272882917699,3261450568073364224,5908728058399096835,9941785183911952,5908735157925416274,747975087248965653,1900820725923645025,2690708471820896609,218216774280479241,504999252481753600,360891602127945731,432348893700030467,152563925718663987,850004128628739,3746998471975176003,1153773849457722117,139949138572555008,1531786892032540675,504406486900675840,849931145382623,217582407577159431,2666134299454219520,13763620585852771332,769]

def w6_10 := unpackStates codebook 96 [217582373217421063,523261994655826688,9522027982315782147,360891602123948547,288523812730175491,74016953823593730,360891602123948548,106119223138713603,846842996916740,217582373218682465,154536775895958016,432349081906447109,217582373217952775,360855322601457408,16503170354693472259,504406478309032202,849931145381625,6054466306139226947,88688806970131457,145242281983804674,95706908152824581,288530633020604932,217582373218681602,75125261544407552,503003480013996548,78250056444281172,4275048543401869828,82472584838512913,217582579359089156,288558125106283008,145242372547019522,145242195951484931,145242198501621763,145242198518398979,145257585238671363,216762339440201011,216740349207514163,5838353979854291041,2816461719629734918,10664829581896320001,189754816283673607,145257739571102212,145273132739002371,216740142883602435,4755804513696032000,846641538334723,145254441036218931,1451566467818651651,145312715152491012,846642192646147,3746998197157954597,152616612032283525,3746998197486354435,216784333917323804,4827862137110148096,865603414065848,905185832682051,850210251291203,218216774280384323,235105272886805248,12394824266786095872,1176002464530432005,5908761546208465408,6989675682478555147,418058]

def w6_11 := unpackStates codebook 96 [1297039999874716679,5843808757414467937,3676626158763517194,1514056116282458115,360852273136273152,217582360602148867,2594076705408942358,74023550893360386,355229117240902148,78250056494481723,3043033669850956292,84185207342957057,72611842387805442,72778968155227394,72780067666855170,1081164167437812994,951107253920007426,158473719486022405,6990570968060068613,234750547239322112,154259630413861411,360852187528889093,360856366179811331,217582367330861059,5836668437116429568,4755804526548428032,849931298734083,360877467336115507,217582368874364931,2666134299447403776,162451743542936084,217582627224290053,4827862120584717568,4827862130264900479,360854790530007043,849931583946755,2028027220169201445,2666134561406256386,15997389508354310700,361053453621069064,3746998210304147459,217640853475362114,374924681951196160,848338769412991,911782902433603,894190716404547,198530018699969347,5908791233019400704,6001134654324771,1324346779279360081,455172942186247521,852340555087667,1516024508033729331,788137631723750658,17367850500946527233,504406478309032202,910404284908275,217504578458027331,0]

def w6_12 := unpackStates codebook 96 [218145323170853639,360891645023175424,503565357534281731,432452229824381953,6990436552824391422,145242260558317056,360855322853662979,234750143583420419,366766297043699456,5908726031156772875,235031618560131106,2666134300053998080,269379275063493890,523261994674029569,6992508024128667651,3676626158763517206,504129475987243011,234750143545607169,360855322668369664,145242234571653123,288520097583072005,504406740268418306,3747012503666961194,288574617780684051,145243175705903874,216740542782898949,217582373232383488,846642408396288,3613294289037167653,217601271056762114,2666134308037862656,2473039158348743078,2666134299449828608,311352006222873139,216745645472482050,5779244269153235968,3746998271235588866,361003975597819222,849929437446147,2473039158308241972,232009048144167680,5045512624871850752,16456545980674953728,529217287836161,2977442442460013138,5207005607104234240,5855523954474811395,523261996070797315,240171822989049859,5621410427222967040,5908803327650779648,6990660161813682944,2468923717689102614,849929118681600,2752825285199106100,850065094607621,9660309212304180]

def w6_13 := unpackStates codebook 96 [852203183090183,2883153907511460675,4755804526553933056,849931231625219,504969093841945410,849931953045507,3397121506923388453,217674869616346370,217638440324718848,235031619696931840,6991365657267929142,852344950497859,455433152337490950,1586955931664721174,8220758182781453325,2162877910351151620,221551747615884563,3746998210586092800,20551190880518917,17800215843465138981,504406478309032202,849931145382648,217582373217730823,74170885451497984,360891602123948548,288520110468366339,73136245009745154,218216774280479236,360891645023175424,365638211319758851,145242234621984771,288523920103965445,73446307288777986,916992748225028,145242234655541857,288516068903748357,852409274533122,217582515102155587,145244146721293824,145242432676561669,360855326093082627,216740456549449731,2666134308037338368,2752825285199135141,217582571389715205,2666134308037862656,4593759631508017,5919137298217317157,146653019826749956,3747007006464278531,226942498558313110,13849694766994830336,238411727635678467,906285345165824,25057058248408131,457749024643410,140844670891590482,5908724456242573138,4593760123093026,848334474455378,915081437333571,941469716402499,4827876744914732867,853]

def w6_14 := unpackStates codebook 96 [929095982590727,5908798929604838211,6992508140043501641,4827981131461317142,850464527220752,2752825285199130164,523262051800318725,2392548297211576323,11262319950562053,2666134299446713381,916992748225033,2666134308036645669,152600119358063156,217582558504813319,3746998210871305472,432443708525464325,5910411913161212739,519046454397068038,435160327752384515,850086319228498,4509105843541510,1585270388877981462,154529831017651716,2666981125230101796,791515408402236160,14629661927505265665,4755804526546780421,288530550527229955,567412442596098,150910169986108708,2666134286731837443,218216774280479236,14218156910313685504,2666134286575281156,900525793150210,4506919670912518,504426531478569779,849931145382653,217582373217490695,918092260000512,506092021094688010,849931145381104,504406740268418883,1585270388877961055,298644963258938113,231937803171857687,9660309212316416,4827862130264903762,850086570098691,360891602123952948,365638211319758851,5908740316268331011,5836677281543618968,5836677224670110976,360855322668959488,145242212392173571,504406487989224197,849931147870712,4827862120584708374,2668945743179416327,25770001666]

def w6_15 := unpackStates codebook 96 [360855329497544710,365638211319390467,504420763423735811,849931145381326,506198660804313636,849931145381764,8720664325569970725,1081168488258732305,846749111420162,145281769963588900,4827862130264900357,152036165959680003,6989589941724643331,8453558116616131078,230535019607820083,5910518256552247331,217582446589318662,145242234722648085,288520119057908485,217582510639613186,360855322677479168,145242212442505219,747879027112411909,217582373217732103,122448254888788736,88125869884965137,292453690508509700,2594076701300621314,216749080825758232,4827862120584717568,747879027112411911,11047613117731313249,3748683752801445121,294148295726071811,75295685847876354,542409976753488388,234750143545607169,360855322677610240,145242219841191939,74178582039036677,543254401683620356,10378263879267517441,3746998210720432386,852409274533122,361053453788644163,3746998210304147459,217582514935104261,145242236937242112,288520144810935045,276977975780640002,4755907872100058113,75298984840724483,830077402951778820,10450321473305445377,5908772210641993986,1176002464530432003,852409275077120,217582515102155587,288530567790986752,217582373218681602,75301183404851712,830921827881910788,9873860721002021889,3320043536651]

def w6_16 := unpackStates codebook 96 [6990433262832783622,1514056115952817408,16727498223152904449,1081289576238154753,1091000316925772292,3676349125554734109,3676346922236707352,527208138634566660,433755357350798161,2099806633453522724,3675784023822763021,3675783937923416588,217606601715352322,224058698602187827,234753460283835714,373573413501227299,142465946454668035,360852608669385220,302588907496416259,152023030328001282,218215687687123715,115725842157601602,216766570536568066,4756716283696054835,5846520323266118407,27306392787493898,27306392784437284,2594180050995778596,9377620740754702897,3685070811758395907,311350908288173314,144602426352141058,216740147279168261,217582362465402977,27306392784333604,649683841635742756,145136853427749634,216737468089655555,2031968273670936371,27306381211271938,3675043961480930099,216737781622440552,131451232240958003,238481885953475075,27306388057358433,233133850111457346]

def w6_17 := unpackStates codebook 96 [910404284911879,6990436827685568322,27340804055257344,27348500616388689,234259750018304066,4755907873379319905,216699731657687935,218059827585337666,218215676345800770,4755907873446428769,5867912421496128333,117745607943194028,10182959063267102289,7010223357052670209,1612581553756459520,5839568934332865361,11119805642315485462,2752547117289452289,217616659930743557,27347066178175073,4683850278062131492,360852651618881795,27306392787624963,2594180050995781156,2027746148886053423,217582725992153858,3675043961534480932,3892027072373279493,5862931376123281505,432348893707325702,18865570886911569,435232976357426698,360855382967846466,1519123756501243157,150893767506068493,217582407913898757,217582363805488405,12968951076]

def w6_18 := unpackStates codebook 96 [2594923317836386566,370423423345820188,217582116358086915,7000004777877243187,3680851599901937920,743455769144664835,9945924989385769493,504406478309032203,849931145382795,217582373217995783,360855322678331136,147493998599536643,217582442540696325,2666134299450877184,218216774280479236,152600162257289984,360852655930606341,360891602127945731,288524555759517699,73140643056256258,298644963258925817,376615876776101122,10522379067346583555,504406478309032203,849931145382805,217582373217998599,216740135367542528,846642408396288,3613294289037167653,504988257365460226,849931902713859,5919137298217317157,146653019826749956,3747007006464278531,238411727635677776,233134948049502976,11196231948261737216,5937539928954003714,11630634540859426,915081437333571,941469716402499,4827894337100777283,14574492957915743061,4827862430912611073,5283285610587508227,1612581553756459520,9080944016366417,2392537315011867658,523262120519795461,235031619868753923,2666174972840643072,916992748225033,2328923970272900133,240171822464058112,235031618468332288,2666134299970112000,157385193962275358,217638440324301573,0]

def w6_19 := unpackStates codebook 96 [926909810681607,5910411913161212739,519046454665482758,432349228707479555,1587046104585732916,294429422759780645,2594677017299714685,1297040249788039941,235032022222439731,1297126930303287333,2324721651009325650,3752061452558799360,720579462554452821,217616600097505810,849931952067072,1298725555511891474,288524598709978690,75322074125763842,544098826613752324,234750143545607169,360855322679183104,145242237339893763,288520157712614149,504406740268418306,849931145380552,720579526677169987,14633890636307431973,22799486082483202,509469720815207446,849931145382812,217582373218000135,216740194558740224,216740255288545536,4755804513696032000,846641538334723,145254441036218931,1451566467818651651,145312715152491012,846642192646147,2666134286595438117,152616612032300804,3746998197486354435,216784333917323804,158751899791275008,865603414066590,905185832682051,850210251291203,938171181500227,918379972214083,216645859876744515,1176002473618522880,5908761546208465408,352496831152914443,6992508141665538304,184472841311641862,6996730160256981601,849932271813018]

def w6_20 := unpackStates codebook 96 [6989589929995090182,3748683752801445130,294429770702782467,1514110052129244418,509558845765337856,849931145382818,217582373218001671,360855322679838464,360864120356405251,849931416174595,523261994674029605,4827862110522507267,158792664912363523,217582726008537861,4827862481412171008,432348893700030467,230816078023010868,294447042041088512,360875186708481282,509476588686278659,849931145381105,294141372171292437,72591986753996034,2018779214949712396,849931950621442,217237397132478275,720666101490598656,2666134299446792485,360891602123948591,145243923030605827,1585270389699773189,10522398845634413060,4755804513696022786,849931147739139,12612049629371237187,2666134299446870276,76005940343931439,218216774280479236,459660048696820224,432348884273272417,294447431607649075,916992748356866,518782988052400737,5836668630730866691,5842964246317916426,6991275484508198166,510684693964989206,849931145380499,849931145444118,2594076705410188310,75340765823436034,337777668684841476,523261994674029569,132582410666770435,13930196610379285505,235031618560131073,3746998210539031040,217582514934580499,849931146757632,1200402]

def w6_21 := unpackStates codebook 96 [217582373218003719,145324655194474240,298644963211804675,852409274533122,217582515102155587,360855329062651392,1585270388880048131,12395896290620539396,504406478309032203,849931145382829,217582373217734919,841617919896142592,6919217890470265857,291929133301370625,2594076692895236099,360855477103559180,523261988706582531,22799786700898307,12264427692237130337,2666134561406256385,900525793150210,217582373250274822,152563925618213376,1297040012728401923,4755824579716318003,73694799002145280,916992748225028,217582373217553415,1513212781990319360,338059143661552132,154529775183070209,360855408484549381,432348884272218115,217582373217620487,504406478309037312,849931145380327,523262051800326226,14282051313469685763,217582514934580481,849931146757632,360855322680559378,145242212509614083,747879027112411909,217582373218004999,360855322680690432,145242208734740483,849931698963205,360855322567575302,419968361888350211,234750143545607169,360855322510624512,793483465563963395,6996730262021230848,145242200195138021,145245074081448709,360855597731545861,849931146690563,217582373396742407,217582373396813312,217582373279241728,1586955931663607040,4827862120584710035,145249420589006851,145246534370329349,145253964663751429,145253968958718725,145243983159755525,4827862130264900357,849931699617795,145253973254099206,145249424883319557,773]

def w6_22 := unpackStates codebook 96 [846641260462342,849931146082582,849931146082838,849931146083094,849931934026006,22799520443597861,217653824330400308,283800443854209792,16655729792070647811,360891602123948546,145247500738363395,22799650582954757,849931145696790,1585356129947551028,1585270388877953981,1585270388877953982,1585270388877953983,4755804526546782102,360855368656879619,360855343272951811,234750143583420419,567412453348608,142465920684789028,846727636583172,2018779214949518372,158751900857008901,4827862130264900357,5839586520826135811,849934638384326,230534603046453797,360855368673658368,360855368690434051,360855350789144579,847545344186253315,547493019008696836,916992748225028,849931146085398,849931145697302,1585270650837337923,1513212794840026053,946881830312673768,846727636583172,145281769963392036,4755804536226972421,474173153542147,230534603046453797,360855368757544448,360855368774320131,360855343306506243,22799808175734787,849931146086422,849931145812502,145249450653123394,14633884053179204357,14705941646193853451,14777999240231781387,17876475783862682635,523261994674029571,154540757385150467,291554294392423173,291555393803584770,289877539059598594,217582514934580482,291556493320323126,291557592826840322,291558692338468098,291559791850095874,291560891361723650,291563090384979202,197890]

def w6_23 := unpackStates codebook 96 [217582373399167239,217582441969620480,4827862120584717568,852409274532846,144581540087595843,849931698963205,217582373399369222,217582373399434752,360853879423833600,849931147739139,234750144216891941,217582373399565824,217582373399631360,567412522685696,234750143545607205,217582373399762432,217582373399827968,1140258007880960,576363136423987,144569505421591603,291930258549125888,1739515370064052994,846676096975618,379146807437034533,17096508623435268099,747879027112411906,360852694585320258,360891602127945731,1586955932435611651,5836668424265073657,846641180124416,234750143545607205,145244047275660800,849931147739139,1513213056799419715,298644958948033781,852409274533122,145254175117148994,145254179412116229,145254183707083525,145254188002050821,291610975344263941,217605463565402885,523261994674041856,1383741980680585219,217584186549076741,154558349567144960,291586180229628677,291587279640790274,12754950703202632962,145281769963586562,893925300634373,145254205181920066,145254209476887301,145254213771854597,157910722183955205,238411522097808133,218216774280495872,235031618514404096,217582371625830912,1586955931663607040,5908726031153628636,289880837599592480,291592777198929154,291593876710556930,291596075733812482,289015521943422210,6989590272454493442,13006734261]

def w6_24 := unpackStates codebook 96 [327076139187699975,9666143170391638019,360891602123948547,145247539393069059,22799620518183685,2666133195858441749,916992748225028,360855350906587745,290375617832091651,217582514934580482,360855338810213888,861900567998496771,862182042971210244,10308481161869197828,291921591305110529,147548962924540672,619025080267520,879046374145729542,378865438982078469,4755839972878533120,373573412142055493,142465946404336384,360852608669188612,302867083938243584,2024407616280593154,522980528240132098,2596888418602664448,2021029915285127579,4630263388402024450,4755890266995901184,158229661795614755,396356350986158853,361415812042458370,504988257370570755,360904955131920387,360907154155175939,145331406855274499,144602426351091715,1409580351619077,8368814029070043684,216745645472482562,570174944071936,113771965717781811,3674949412426350594,846968423186972,15939083516532424785,570222188691969,131451232190626355,238482972580200960,5836668657249308928,233134948107764224,4755803127460942080,3265680107154552325,25]

def w6_25 := unpackStates codebook 96 [849931146297607,2977442442460013138,5865464742461591808,5836668725975273825,4827947861037564672,134899082970792785,241016247373349376,848746791325952,22799486120296529,5567293912252634435,217450702393376771,5908808487026053376,1945645200207642693,4755923536137226849,4755803002906870191,111818134113091662,4755881754324451840,118308667983847680,5837115165594683985,360727993910972796,22799486084854784,3747083950464770356,2666175243338908421,4755890266995753481,144558445884932099,849931953045509,852130607202385,217582362952007761,18295887478411520,5836668437115668005,852130129257728,849931869159505,2595762244287725649,375208501892678230,237289126268829699,5908782098746986752,6701428814205027840,3752068322058896977,3748684023401022215,3681136694780362755,1699845832572963]

def w6_26 := unpackStates codebook 96 [1591466115426353414,1585270388877952479,5836668437115701152,217582373401400832,217582373401597440,217582373328459264,145254273901416704,145244159253414661,4827862130264900357,849931699617795,217582373328524806,1586955931663607040,4827862120584710051,145244047584919555,4827862130264900357,374935665470623235,3891960009747081219,291607070950576640,291748907850073346,291750007361701122,290381115385120002,852409274533122,1467856680360982,474241699087683,720579526677169987,9373686271538692645,9445737281425114124,9517794875463042060,9589852469500969996,11967753072752591884,234750143545607175,217582373410575872,217582373328852480,902714439617692416,207752722118935044,108127073037779468,360855477103559938,235031618560131075,262093928202895429,217582514934580482,360855372029101568,360855372045877251,360855343423946755,234750144757825539,217582373410903552,217582373410969088,217582373328918016,290386612943274496,852409274533122,849931146136854,217582363453136150,4827862120584717568,5908802989467894535,217582372112370176,1586955931663607040,1585270388877952938,4827862120584709601,12327759568988799829,1585373734431228935,4827862120584710060,291891264893223687,2666134286933164035,916992748356108,234750143579165733,4827862120584717568,747879027112411911,852130607208033,504967844006462274,360891602127945731,393219]

def w6_27 := unpackStates codebook 96 [852130127610119,423925529952072454,218216774280479236,217582373299230208,4755804827244700928,360855343491055619,234750144942374915,217582373329311232,190301273563022080,217653837248987652,523263739975328000,11827870991529476099,360891602123948547,145249536552861699,12688329014155150085,234750143545607175,217582373411231232,217582373329507840,1586955931663607040,4827862120584709605,12832444202231006033,234750143545607175,846675576296704,4630544854835921957,906092139342069763,554811368403173892,916992748225028,849931145700886,1585270650837354563,1513212794840026260,219606556979236125,229458181162808064,110659274035901184,216740457151988482,11179060187960452096,504979461272437249,158229618896273411,16007200464550494981,916992748225027,3541236694999241765,2666134561406256386,234750143545607102,4755804526549869824,852131194404867,13484903197172847141,144537555159941633,2666134288476667907,366819069309094148,166690361006227467,4827862438415433731,4830677099075339064,6989589942812803900,2328924104715297051,11630634025964032,915081437333571,941469716402499,216654651674789699,929375088497987,5908798929604838211,73]

def w6_28 := unpackStates codebook 96 [6989589928872837382,5844354098002551067,6994664518659494246,14290312293799494041,446685285011716,11619850127115559490,112646066469470209,4755804527153905667,4755804527070019587,849929638772739,11262319950562114,360860974664123187,113473998087651331,217582579979649794,504999252481753600,846647880056835,4755804526546756645,218145312754434051,4755804526549607680,2666134287973351427,916992748238082,3892028170312549684,3680010794872885760,432348893699638091,435160601761022771,8453562581524766033,145249558028486210,10742773975131095813,10814831568145744908,13048616983321510924,234750143545607175,217582373250274816,918092260000512,1586955931663607050,4755804526546782134,360855351326015491,432348884273266691,910404285156886,1585270650837337411,4827862120584708857,2668945743179416327,918092264441090,231937597111735814,916992748241664,849931146139414,849931146139670,849931145820182,849931146139926,849931146140182,849931146140438,849931145820438,289892932222388035,850210251296514,145245460628505410,4827862130264900357,849931699617795,217582373412017670,0]

def w6_29 := unpackStates codebook 96 [217582373412077831,217582373412148736,217582373412541952,217582373412607488,217582373412738560,216766535622596096,4827862106911159296,4827862130264900357,2668946081358063619,360891602123948591,145255012636164099,145255016930738949,145247586637316869,217638440324301573,913129013755851520,913410488732549636,913691963709260292,557063168216859140,916992748225028,849931145821206,145255034110608194,145255038405575429,145255042700542725,145255046995510021,145255055585444613,145255059880411909,147496062146315013,217582373821219589,523261994656023296,23081244497739779,2666134299449697546,915943789242287362,916788188453077508,208315672072356356,298644963258925747,360899457568670978,1585270388880048131,1585270388877954235,1585270388877954236,1585270388877954237,1585270388877954239,1585270388877954241,1585270388877954242,3746998197567095525,852409274533122,2668946081362281283,3397121506889827237,217582514934580482,145255398194415104,185814166613917699,360855477103559172,260670017744535555,298644963208725171,217582579359089196,290409702687457792,852409274533122,849931146151702,849931145701910,216740138620002070,3746998197483218176,1585270650837337346,1585270388877954251,1585270388877954252,2666134299447394764,1658491244793431060,846745084888322,4593759631508020,4834896027146448722,1069838822802183,15142520318595188050,157385193962144258,849931698963205,217582373415360006,217582373415425536,145244055850325504,5]

def w6_30 := unpackStates codebook 96 [360899315879772423,22799486082495488,849931146154262,849931146154518,849931146154774,849931917261590,158751899788510245,4827862130264900357,2668946081358056707,154529775183070119,289896230857736965,217616664219550978,426740253999837952,924669487800975876,924950962777686532,925513912731107844,190582748539585028,360908107716635652,218216785040703491,4995054953669280512,144933383808504320,217582558504813317,1586955931663607040,3746998210015790573,850141531800870,849931145821974,290411901878272835,850141531800834,849931145639958,849931145822486,15786812140914278949,15858863150800700428,942941184949617676,234750143495406332,2594076701113328640,1750813937609539977,4755804513698578435,3674940715133304835,3674940625389617925,18577645922951939,2666134299439997962,916992748035084,234260847952986676,4972892080877028096,793483680411570688,3674940870202773760,4755839703150756615,158229661795614789,2666134300268692229,218199182094565908,3674940615980819712,217582575684682501,311352006222885632,13484903198246306562,144537559454909697,2666134300268692229,217636232141013620,4755804513779328256,3746998195288473603,3747000670998561374,216766741731804439,216823916335940096,213504]

def w6_31 := unpackStates codebook 96 [847070697947399,846474485171010,178512421559020596,15204772466615517187,846208465634049,906285344313155,216664551574420547,9660309212316416,5207005771639824466,5855523954474811395,17240623812870078467,4827862130264900355,848583582548821,21958634481339715,1111958443248978,5908724370343216466,118326258815860809,3753294007495625313,217616664219551014,11471512688758305536,3674940934627263233,3674940853022884664,123291756400935359,11349179423212035,7012498593329250385,2468535552568353617,3674982659381019136,3674940870202753864,846483075105617,240998655207786803,518758395028648704,14425874045712138243,3674940926037328643,4755803058741473027,14790384462352875938,111818134113091587,284644065654358528,424694960701952,4755881754320287042,5839568934332865280,5837115165594682262,360860974688391548,217636232145010691,360731227994665472,849931953045507,144908094873470259,773]

def w6_32 := unpackStates codebook 96 [849934585495814,518758395080220197,217582371676160003,3413206249574314752,15142509344685294850,217636232141013506,849931126973696,152048323384247603,360908094802362371,235031618560131075,23080954571653189,218199182094447370,19494341747880704,2668946012638380610,900525793149468,3674940615983244550,217638440324301573,235031619696931840,6991382523604500534,3748683752838267349,435160601858163971,850150726960722,3892010578126505252,15371073949714629120,514556075521167617,432384060623814659,435160533138687283,145244369708254786,13985365706837852933,374643206970803207,360855373455163395,360855373539049475,360855373555826691,360855351527342083,10670716380073099267,523261994674029570,23081244497739779,2666134299449697546,427303229672588546,360890502612320772,289900628910604291,6989590203681932546,217582373245752842,852409277043200,720579526677187907,374924681950855717,145255266039234563,145255270333809413,145249626746782469,16651496686241186565,17300015031559259148,523261994674029573,428147628887375875,360908094798188548,142449428014432259,216749080825758232,4827862120584717568,747879027112411911]

def w6_33 := unpackStates codebook 96 [849931111366919,930017538077831942,930298987335188996,930580462311899652,559877917983965700,560159392960676356,931706362218742276,932269312172163588,142732002498773508,1658491244760072716,846745084889861,128707731686490676,235031618560131075,794097027348824099,1586955931663607040,1585270388877954289,1585270388877954290,1585270388877954291,1513212794840026356,2666134286553908370,150910169985975372,849931147739139,145255343348253506,145255347643220741,309624162672968453,2594076693345862402,291648757853127067,2666134300268692229,140546173382754820,918092260000512,2666134299458810890,152036069893014063,6989589941724643331,218199182076494342,720648508734124800,849931146164502,849931146164758,849931146165014,849931145824278,428429103860089380,935928486869402116,561003817890808324,145281769963390028,309631038915609349,217582373821219586,217582373331211776,216740150771455488,846641178617088,2666134286595381285,216791807210685464,145243871742681344,216740145685397507,3674940603127047424,216740216633819906,2666134286599529728,2162894403025372223,216737468106408706,2032249344770913280,846813804364546,642962514137776692,4827862110790942723,4827862336423330626,4827862121674965818,4827862362193134343,4827862293473657667,5908728965958209539,2545097007081456300,23441932243456]

def w6_34 := unpackStates codebook 96 [257834385863868679,747881888080744704,1900929577507685985,432348884273273185,192532401648502579,1007436122964480,329631890854510658,216791807210685464,846641175733504,234750143545607205,145244378004461056,846642192646147,234750143545607205,217582373331473920,14922114428307645440,14994172022345565188,154248300206359559,215896474351829765,145263237129241092,849931147739139,145255983298380610,145255987593347845,293862848172393221,217582373821220098,218216774274667008,191178726741066496,849931698963205,977023833469301510,977305308445868548,977586783422579204,563537092681204228,360890502612320772,360855338390781955,216762145916125187,4755804526546789632,360855351812554755,1585270388880048131,1585270388877954453,2666134286600635133,218216774280479236,23080968508359424,2666134308038518026,218199207813776642,217582373331867136,217582373300409856,2594076705412097280,292056771105850626,290437190478136578,4540147488367248642,4179907961164202500,1324339778396816133,235031618560161121,154540758706160783,290438290090230533,217582510639613186,217582373428794880,216740233269810688,145281769963401984,747879027112411909,849931146207254,849931146207510,846662675327254,916992748225076,234750143545608485,230246543918244864,0]

def w6_35 := unpackStates codebook 96 [217582373332123911,11679522696600888320,1735574719366824973,158229618892407308,218145392494117637,2666134299449828608,311352006222873139,2666134287383790338,649684953998885439,3101821958619906,11313662388563234868,4827862439502545668,906285344294046,217171426434825283,27306306901984000,9097359784044129,4827904232705356626,4827862375078036296,4827862478157251409,4827862465272349447,5908808487026033485,328571459004923973,6990322612022825472,850086570909962,191178683841847604,11262319950562053,234750143545608485,2666134299450025216,113755473060495902,217582558504813314,2027745779553608704,846968154751746,134303146360072228,847148543378178,15218507578777338404,846208197198593,238465380417615156,4049580502898586368,3676629466780794883,848325616075580,5405784102383238963,235034911441027075,6989675694759411766,1298816141943853318,10827325655328322913,9079767596924929,3674982659379032898,3674940870202753864,846483075105617,240998655207786803,3676732798473286400,3630103003989]

def w6_36 := unpackStates codebook 96 [4755923265213956358,4755807461082923439,14862442056390803874,111818134113091590,4755881754324451840,11335871424989496463,459659980004675842,115212421766186578,112629579986861137,850086301008645,191161091655803172,11262319682126597,849931145629718,982934807980081700,983216282956792324,565788892494889476,360890502612320772,360855329062649859,235031618560131075,432348884273269248,290441588524648243,217582510639613186,217582373332325888,983497800832729856,215634021466833412,241016247394042372,918092260000512,1586955931663607050,1585270388877954471,1585270388877954473,2594076705408944093,290444887059531010,217582510639613186,216740482384467456,4755804526546789632,360855333760270339,235031618560131075,432348884273269248,849931146209814,849931146210070,849931934234134,154248300206359589,145256120737334021,145256125032301317,145256129327268613,157914020718838533,217582373821219589,18380878942128186368,298644963292484610,933773134988546,720579526677169987,518764979198165541,360855376995155971,360855377011933187,360855377028710403,288682292528152579,2666134287383790338,216791807210685452,4755804526546789632,360855377079042051,360855377129373699,360855377146150915,360855377179705347,360905921361477635,849931147739139,115710404734550564,145281769963717132,773]

def w6_37 := unpackStates codebook 96 [234189396853326087,918092260000512,154248300157740042,234243283113476869,2522916291401429760,292098552715297280,292099652059333890,292100751570961666,292102950594217218,292104050105844994,292105149617472770,291709325431473410,852130973879045,158751934193603621,794066215868826375,6584544143161308160,4827871247356506194,915081437315774,852409274552643,360768680277050179,4755813314103345155,852130489761803,235031618556068389,518758396039726592,360904812790153219,849931147739139,287128665551340068,145281769963586098,145242814928651013,217582455425598213,2594076705414128896,289631248454976770,289632347966604546,289633447478232322,145340138518676738,147494919685014277,217582571389715207,5908726031153636608,4630545019336393172,523261996070797315,235031619734536195,850150157519360,993630882814428468,568885117238706692,201560272631300612,145281769963717132,4827862375078036229,2668945743179416327,430680929393116418,5765774104921965106,849931950621442,846642509315350,234750143545607205,217582373332981248,15930920744838636544,158470424806820867,846643048284163,234750143545607205,217582373300803072,154248300157740032,145246577320002309,145249777070637829,145249781365605125,288726307804545797,2666134287383790338,176244017401758258,216741792870040327,12116171171072]

def w6_38 := unpackStates codebook 96 [849931414536455,4827871247356506194,4827862448092480320,3749809653748335367,217637331652641205,157948144053780491,217582575684682501,4694158233898923008,145331406850164482,13485184672152616963,130363596197921281,505035536365454594,217582368069058563,849931107902720,1671961374580343845,846968423189253,918092259883572,3746998210007806986,906285344313090,850210251291715,135480016220841057,5908758247671747072,16880336005784142292,4827862409437774594,915081437315774,941469716402499,938171181500227,21958634481339715,23081262998635858,1612574090278363419,369633819076404788,849929823322115,12323313130158635060,5908766705584177922,811492405374287883,3747006998562216192,3099746617721607,4755804526547117322,849931953045507,12116090385512668709,113755473060364801,217582558504813314,150629794521101056,218145426853856007,216823847616463360,4755804535143277824,846631958478851,8801159584791276581,217581849818432258,3674940624852886784,360744490853663187,375263318614605827,3746998219682611203,931505392256823,523261994673996084,849937708613635,210995]

def w6_39 := unpackStates codebook 96 [852370653970695,216664482854943795,5855523954604979200,523261995852693507,235031619935862787,188115445559197750,181376977343631616,6990325910211752033,7372704099720253718,16231645208172911441,9079767596924929,3674982659379024962,923808810861290,522474731430133299,3676732798477139971,846483075105617,135165163476207923,3746998567319896839,216719527155809543,180780602382041856,235031619197665283,4490651785694937104,436858305860096,22799564683610962,1612577156823583329,6139278621881209441,230528020106117123,11691907589842534511,9924193265254401,436789584442434,18577663102829890,459659980004675867,258764658634266209,5871657081493329489,2666134299969061274,192303484371142405,811492529709187075,1585279176467023360,2594076705408943286,288665877245789442,217582579359089161,360860974661714432,360890502616317955,3]

def w6_40 := unpackStates codebook 96 [1585270375985185029,4755804526546780611,3602883021942030339,360855325254221827,2666134300053995523,217636232141022722,3609072164355318784,149785369590956658,217582635814224645,2666134299450746112,360908094798188548,4827862106244317187,3749809653748335367,360884064406405893,849931466506243,2666134299446707493,916992748225052,379146806833074213,156540769036009475,360727784051442437,849929621995523,120263482385175348,235031618560131075,3746998211092679168,375826268564030141,3746998210958458883,218216774280260357,235105272886805248,3261450568080311040,17100730803853393923,9941785183911945,10975835333425367890,11412414342466961409,6997011702638600450,216642493047964149,2522916291401429760,360727929627361792,3099545074728963,3099545359220818,849931145543702,3674940615989658149,145256279651123973,145256283946091269,145247668241695493,849931682185989,846642509101590,158751899836482597,4827862130264900357,850004965720067,152600119492150580,218148613719589639,218199207813792512,217582373300934144,15354459992535213056,15426517586573132813,16002978338876556301,154529775183070211,217636232141013716,217582373292742144,15930920744838636544,12968920077]

def w6_41 := unpackStates codebook 96 [217582373281267975,14777999240231789568,9301622093349258241,8220758182780339205,234260847952986628,918092260000512,154529809509463050,432349150525458181,852340555071539,849931145707030,12106803639973053250,217582579359089921,571981341982536448,397185381445206532,916992748225028,852130437130774,298644963258937637,933773134988546,852409274554435,3749809991931790147,217637331652641246,15202968788074536,145256365550862418,145249824315278085,149748540564833029,217582373821219591,218216774285476608,360891645023175424,157914055078969347,238411522097808133,468398550553019136,145281769963390034,293864261216633605,216740641835582210,4755804526546789632,360855377884348419,360855346125078531,1585270388880048131,1585270388877952388,1585270388877953011,1585270388877953012,9449959406075785492,177651392285115395,217582575684682503,505037735389254144,846642511413251,2666134299446721317,4550043011496673664,144904796338587394,217582854857556741,3746998197248337152,216823916336448791,4054084103774024704,233134948185407491,10471432090804372224,140844141038927873,9097359784041313,459948047839314,10251037225445763410,4827862409437774595,915081437315774,4827871247356612931,5908726040833819480,14315356171]

def w6_42 := unpackStates codebook 96 [929095983825159,5621410470117355075,5908803327650779648,6990659062302055168,139105856050119446,850086569444101,365693169402454324,849930511187979,3169892694164788,4755804526547117338,849931953045507,3397121506923388453,504991555900343554,852130573647875,523261994674055205,156540769036009475,217582726008537863,3746998218890814720,916992748224927,3833689195801589044,852405851783941,108425040689051444,217584053405090567,374924681984750592,4827862375078036296,5908726040833819467,11264065849989988363,7015870885233033218,3170331469963526,234243255771345670,235031618561061888,852129567999488,139966730758588212,9386346062383611907,4827862293473657602,2545097007081459715,3186384723333632,6992508025432970578,6994759920004784496,230528054279627034,6991286467779625357,9589876994049724950,11967753072752591877,2473039158348743681,5836702513436435712,177664680865710592,217582635814224645,2666134299450746112,217653824331907588,216643660854022656,50807552]

def w6_43 := unpackStates codebook 96 [720579247574417671,1667739249979563557,144541957501420802,217582476900434693,360899457568686592,850004128628739,4770437918261575476,850159583888133,1153839596866719540,850172468809984,523261994618062132,4846717637893488643,235031619197665283,5908724597976465814,199374444510183440,802995677909504,10975835333425367890,11484471936504889345,6997011702638600450,446685221642521,4762838433109053507,4506905346310155,5836682722263957585,2540604135175304192,289217832250524160,217582514934580482,130065629855089345,360908094798170372,849931231625219,145244949527397186,17011784656430826245,17083842249445475341,17804418189824754701,17876475783862682631,12976559389283582983,298644963208745473,5908726361835242754,218216774419742736,9924234902192896,154529775216631333,432349150525458181,292151329105839923,292152428617467138,289283802780599554,217582514934580482,12610979458019492271,360855352433311745,360855378152783875,360855341930774531,360855326143414275,360855352466866179,217582375198392323,933773135532544,720579526677169987,235031618556068389,18164706160051160576,298644963258938119,3676769176795677954,197890]

def w6_44 := unpackStates codebook 96 [231937597121888519,339764486196249344,217637331652641284,2594076705411039272,290063356527117061,217582510639613186,217582373293331968,290481170945757696,162467231144543490,217582627224290053,3747007006461142272,850210251290626,852409274564419,145679952203744067,217582485490369285,5908726031154881792,4755813314103345163,849931550392331,217582545619911490,3746998210300880128,378922493307847093,3746998210908127235,3099811041707320,3746998210958458961,852409274564357,918379972214083,4507185925270851,5908791233018441810,815714489542508579,206411317928874496,448952932848128,6990306119069532241,6996730262022414598,811492405374288357,5836677226719090944,22799520409007104,720588322772288307,793483539131269186,1592585465524200704,2666134299446870677,217637331652645634,114931950641348624,145250438495621376,311314511476818693,217582373821219586,218216774285935360,360891645023175424,1586955932703654731,4827862356807911046,305967689510159109,216873188821304066,234750143545619456,217582373443737088,217582373443802624,217582373443868160,217582373443933696,846642513253888,12919047205]

def w6_45 := unpackStates codebook 96 [3101821157572871,5693170053604855860,4342314479544107011,2473039158353002499,4827904232707346944,4827862375078036296,4827862478157251409,4827862465272349447,5908808487026033485,1945645200207642693,217622162152950369,374924681949557760,217582395296065539,360908253661708800,852130607202307,154529775183081253,237289126263719221,432435725087228672,519039871150679633,435160327752384515,145250442792011346,9445737282448392965,154248300206359560,145257052745237253,145310709771666181,846662677626883,15002616271596539956,216768940754534914,2032249344770913280,846813804364546,479144077692174900,13637744110604582915,4827862336423330562,4827862121674965818,4827862362193134343,918379972198897,4507185925270851,5908791233018704210,815714634207068868,10403596962096304640,6994759851285569796,2164301886861762926,849931950621442,218145435443790658,360891627843306240,1586955932435611651,1585270388877954696,4827862120584708539,4827862130264900424,846744817106947,3676732798473142820,2814763507647304]

def w6_46 := unpackStates codebook 96 [145105865299394823,4755804526549925891,360855346225741827,1585270388880048131,1585270388877953157,4827862120584708480,4827862130264900416,846744817106947,234750143579357733,3746998464241099008,3674940877937263367,13048627966576173827,154529775183070210,233348476589770003,210616949913371392,614202588493119491,130347103523504644,239045922557067780,918092260000512,4827862129224852746,9854953657335811,1585268773990105169,2666134299446870694,1153839596870370562,802995677909504,16939727198778228817,154529775183070209,235105272883023621,3186385284711168,230528353818559826,360855380736475171,360855380753252355,360855354832453635,360855346259296259,1049925852441214979,10826396218528432644,649684928228885508,3101821958619906,5693170053604855860,4342314479544107011,2473039158353002499,514923631235584,4827862409437784402,4827862448092480320,4827862130264900440,4827862430912611157,5283285610587508227,1612581553756459520,369633819076404788,849930511187971,146689145467766068,3757409478102745861,504999252481737986,849931869159427,374924681950855717,5908782098746966859,3748683754197222912,100664071]

def w6_47 := unpackStates codebook 96 [435160326917259527,145246388342883922,1592866907214578437,1585270388877954707,1585270388877954708,4755804526546781334,360855380820361219,4324023002323091459,9746634031533064195,4827862130264900356,849931699617795,217582373445178886,217582373445244416,217582373445309952,217582373445375488,217582373245949440,218216774285935360,2672430124468749056,901625304777986,360855346276075018,1585270388880048131,4827862120584709514,849931682840579,290635102738711347,19425359690925314,849931145677590,4827862120584737814,852409274533000,793483680411550531,154248300157740032,218148827847393727,9814195026652250624,6989589951134302980,720648508734124826,849931145615126,217582510807188291,124999121865224960,333058564778426884,235031618560131075,360891645028335689,734487776330503,5914303983386706,360855342014660689,10166313522422808579,154248300206359557,145248282422018821,849931682185989,849931145480470,374643206971916837,17681442616255774723,217582373230155265,217474891644621312,918092260000512,4827862129224852746,6989589951134695427,217582373281404441,617298856132166400,617580288209650180,182982924168397316,360891602123948548,6994759825246654467,288695564092465433,197890]

def w6_48 := unpackStates codebook 96 [793483465523134727,7024596284715585792,8935145178313089305,4755804526553924630,217582392916115459,849931105215744,2666134299446838309,150646287195315721,3746998197570240515,111185038162461228,4774660043150917635,4827862118508462083,4827862349308232503,4827862130264900357,4827862387962938173,5908844770909750061,284379887476801552,5908735157927629312,747909116551299093,1900820726326298209,12188178001680235617,261530935345086990,2666134561406256386,12332263167592894122,471792742947947022,145474343361774850,747879027112411909,5908726031153542949,235031618560131106,217582362784238080,918092260000512,14926336552960668682,916992748225026,2666134299447171365,11107284068948117133,1057823644459532808,148248411198653698,360854790529352453,235031618560131075,217582379896998400,849931324826880,2666134299447571493,14998394146996226204,218216774280479233,620693048527110912,146540869640717570,360854013140271877,11620131476552744963,2668945743179416324,158751899785233560,747879027112411909,2328923970272900133,240171822464058112,235031618468332288,2666134299970112000,12968921248]

def w6_49 := unpackStates codebook 96 [217582368117227783,4755804526551180544,360988518184452099,523261996070797315,10386719110770917379,918092259852805,849931222983946,4755804526546947621,217582393100664835,849931223115008,2666134299447174181,11899917603365324431,1665809594154549768,846968423189253,14051850962004699956,4827862439502545667,906285344293830,216877856830209091,934586695893760,2977442442460013138,234260847957394176,241016247399039744,240171822464058112,5567293577322644224,4995055271769473027,20637833333133824,747884031271174226,3746998210622920289,2883153907343885601,849931325482240,2666134299446798117,234750143545607824,849931188380928,360858144898810690,116289847366385667,2666134561406256386,11683744821251541159,1066830843714273795,148283595570742530,360867207279805189,217582371156066307,849931106002176,720579526677169987,2666134299447175461,12260205573554966228,474044542761632264,2666134561406256386,11755802415289468306,269975184646406659,148297889221903618,360854923673338629,217582393268436995,144559549687480832,4755804536226972421,145968024256577539,360867271704314629,217582393285214211,849931223835904,2666134299446846757,360908094831734622,146560660855128067,360854021730206469,3]

def w6_50 := unpackStates codebook 96 [217582371707552007,849931224098048,2666134299447587621,16727776403906498292,2030882638948270594,849931950621442,19425359690925891,2668946081357857362,17880697908513342868,474607492715053582,2666134561406256386,15863085275451361462,360908094932588289,218216774923059203,5621410427222967040,2883153907511480832,3101821145457920,218216774280479284,474889010590991104,850210251296514,166642773200470850,2666134299450015747,5995417016856937384,849931950621442,360854945148175170,217582379997659139,1117777814499050240,146571655966295298,360860520015725317,217582422662119427,849931338589440,2666134299447625253,368226444327080727,3746998198442655755,360721401110005036,4827862438415433731,4342314514335662904,5908724433480253443,5908760448225837059,11696411189487730720,3186385390534657,216944927039506499,239045922560951040,218216774285935360,938171182043648,21958634481339715,23081262998635858,117729204149838107,371041236859699968,3746998210539028483,361386605644809491,849929823322123,375826268698264116,4827870917586845707,4193977201340713731,793136033578355461,809877175460643584,12929680128]

def w6_51 := unpackStates codebook 96 [3169913883853063,11262585366850883,4827870965012630354,4827871046617008958,199578140879290787,6001134512460288,747879361012668498,1900920781414663777,128690147593099617,4755813314136899595,3677752092999811083,2668945777270721315,234750143545607321,849931224753408,3746998210720269349,850210251296514,523262030325490258,1383741980680585219,3099545625953029,3114104692774994,360867993258822466,217582376289894403,849931155416320,360860528605659970,217582393570426883,846967576274176,934585638912564,10975835290475696210,235031618560131073,3746998210622917120,793483680244499731,148488104734048768,360868006143722245,217582422779559939,849931108689152,2666134299446924581,5991194892255234240,4827871247356593410,3749809653748335367,2666143357499802373,234750143545608385,849931225146624,2666134299447627301,15430739711223795599,1121999939149562372,146581551570945282,360868044798427909,217582372699570179,918092260000512,10746996133084869642,1123125839056405007,148504597407925506,166635299957375749,5908726031156772867,523262159174500835,235031619734536195,233063503750302208,50676480]

def w6_52 := unpackStates codebook 96 [846647961846022,3746998197835394341,850210251285506,360860562965398338,217582423014440963,849931339965696,6211589798974463013,904907532010245,216596381853503299,10034864407662183168,4827862340718297859,848733906404156,8309815729738417475,5908758247671747072,5207005771639816675,5855523954474811395,523261996070797315,6143757622551117827,17096508624609673219,846272890143490,5908798929604838211,9538935589178507337,11556529530599792898,5865465060290617602,2468536040787497313,531347586171392,850086569453890,916992748233012,217637331652492083,3674940606283710504,10963169040809346307,916992748225030,475451917644959795,923877530338562,2738754367283790658,234750143549865987,234750143547978752,846639142020352,10016625695880522804,846251415307009,217205511295275843,197387626007905024,4198199291451473923,523261994678288387,4846717637893488643,4827862111629803523,5908740317305111341,2545096768632258622,5908746153042334208,408]

def w6_53 := unpackStates codebook 96 [6989589930146267398,1324346779279361195,3754138425429662305,2673449680985850643,4827862110753129443,14421933395716080389,916992748225032,2666134299446974501,5855523953480697499,3199848217231622147,3746998219695981317,216596381853497090,234260847953003264,916992748372736,217601271432022625,234806205720511232,519039904349762560,1369660342556166915,523261994678288387,1127347963711062019,146589248152339714,16439546028778062597,218216774280479235,365693212301673216,217582393788530691,146591447175610880,360852969463218949,234750143583420419,3099545626632448,145975720664564531,4755804536226972421,217582423232544771,849931225867520,146593646198851395,12044032792464458501,476577817552028175,2666134561406256386,14926336552958300074,916992748225032,2666134299446721829,523261994674029449,12476389337870827523,476859292528738831,852409274533122,3746998197145906213,906285344313090,13187389919192104003,9660710221013249,5908724722530525266,5207005771639816675,5855523954474811395,523261996070797315,240171823106490371,11630634054009600]

def w6_54 := unpackStates codebook 96 [216644481930494215,19511934655349504,747908701309913426,11614148375942753,2392537315011867658,217583160051892997,4827862110887556096,455455100995905539,218200393227256602,3754313253546891776,145384183844962307,1972858125757186821,2666134299447635493,16799833997944426415,916992748225026,2666134299447636005,12908723919896317874,178495817215443471,4827862121674965815,4827862430912611079,6989590203681931694,1873500765869728010,2673538501076583220,11035226474910191540,168362718053859845,4827862130264900357,720579526677168831,5908734818710197857,217582366944991744,333902989708706560,23081261677608963,17316903564488291338,325144391705559042,20551259597767938,230528018898157649,217582423568089161,4827862120589305088,747879027112411911,4755804535190197857,1612577155431071747,230552611793864499,5842864516192340480,849931141129494,2667178131085002035,9954362564341272508,217653824330662401,218216774255464960,365693212301673216,6996904984045682691,217582423618421237,849931226129664,4755804526547096101,3]

def w6_55 := unpackStates codebook 96 [217582423633035527,849931226260736,360968726968795971,459648649940631555,144570546655400545,815714659976872709,918092260000512,23080995385586698,6989598999806566682,849931342456089,4755804526546813989,850141705732099,5839480150309405491,217582393956303258,636737079300403968,145693146175702274,13701357455336801029,217637331652641281,1828763131515568144,361651373818902113,849990154190851,9093893560537694772,217589890265645829,4827862120576791552,6997186460059173639,217589894562402570,3746998210014360576,236512647766671760,918092260000512,4827862120699606026,217589907446169603,1176002465668412416,918092260000512,3746998210130818058,218216774280480156,3746998210246423552,195963758445924292,4827862130264900357,217597496653381635,3746998210246620160,1137216080566357959,3244000932823827205,477540233990659,217211008853411651,280687769335055104,4755804527637037843,360800566120611843,5908726031727198211,5567293577366798377,16299663946531667971,720579526677169416,2392537315009542452,523262120519795461,235031619868753923,2560]

def w6_56 := unpackStates codebook 96 [217597517288964359,3746998210247013376,918092259853726,3746998210009904138,640412746672047519,217585225931162373,3746998210011739136,264378670460945171,4054084103778271235,4827862111260704771,848471913399100,8647845869464323395,9097359784018017,4827860665932720466,4827862375078036296,933773134987691,852409274554435,929375088497987,5621410427218145347,19511933422883328,12349181341416311122,1139186501470019844,217597543897367301,3746998210247341056,640975696625471442,1140312306618467077,217597561077236485,4827862120612377600,3749809653748335367,1141156730240307157,217597573962138373,4755804526662267904,849990540066819,16731998528558061876,852409274533128,16804056122595990068,3746998471975175432,203845057793822684,4827862130264900357,217597599732596739,3746998210248193024,332479122150592479,850210251276986,217589967575057218,3746998210131735552,191178683841841390,217597651271549701,3746998210248979456,1147349179727939824,217597668451418885,4827862120596648960,3749809653748335367,1148475079634784239,217597685631288069,3746998210249503744,1149600979541626867,217586342622659333,3746998210249831424,1150726879448467697,217584444247114501,0]

def w6_57 := unpackStates codebook 96 [794045195711938823,918092260000512,3746998210249962506,1151571304378599666,217597732875928325,3746998210250290176,183578859470655487,217598299811611397,3746998210132194304,218216774280479719,1189570469133763328,217598312696513285,3746998210259203072,916992748226805,234750143546062388,3746998210259465216,646323721182972151,15218789054783947525,850210251290369,6989590203681933123,4827862382607021066,850210251276989,217598355646186306,4755804526663578624,849993593520131,234750143546063668,3746998210025436160,217653824330334623,916992748372736,849938245487201,217590040589501250,364950122829922816,849993643851779,10679160629372162868,362819269295277328,849930511187971,13057061232623785780,933773134988545,720579526677169987,9238008748613107508,364961117946184969,849993811623939,9598296718803246388,852409274533124,362159562486186819,849993861955587,14137925143192706868,852409274533123,918092259828547,4755804526624584714,217638654626037763,852409277043200,216644760365124931,1198296193411793664,217598445840499461,4755804526624650240,364971013724766211,849963310645251,6359927111746239284,13006733315]

def w6_58 := unpackStates codebook 96 [847427146088711,4827862120710419466,217598454431088643,3746998210261234688,1199985000372834470,217598471610303237,4054084103778219008,14358320050883198979,5908726032243884803,11630634540859426,915081437333571,941469716402499,938171181500227,217478190178979139,335608333501416192,5908803327650779648,9454206123799288576,361561427993101577,849994046504963,12480600480320367668,362966599558432016,217583164346884355,3746998210141762560,1202518275163227321,217587480788992773,3746998210262021120,218216774280479421,1203644217969296128,217598531739845381,4827862438411973632,4827862130264900357,12264438681728732675,850210251291654,3261450568115285812,22799632082075651,13201176420699179060,364994103295018256,4827862439304626179,4827862357898167096,25057058248393151,9660839070008146,5207005771639824466,5855523954474811395,523261996070797315,5567293578675421187,4995055271769473027,6997186798242320896,13417373795885318564,361018269248980240,2450876290074542083,5707186774921466112,217206610806899144,54149888]

def w6_59 := unpackStates codebook 96 [850261824504071,911782902433603,235105272883429187,7999311030472491776,4593759609639424,5908725753322683986,815714494760222755,448952932848128,6992508044145918033,6996730262022414598,23080995607740918,4827862120616440857,10030642617953468675,923877530338569,12336485292244516404,362976499458049286,9310066343644692483,5908726361835242753,239045922696331280,934585639060224,235031654173773906,361085339833534976,235031618560131075,365008396951289872,849994533044227,14209982737230645044,4827876744914732291,3749809653748335367,281813626342672783,523262030325482245,14426166501545541635,365012794992690448,849963562303491,365013894504318787,849994616930307,14930558677609926196,360788471318775056,849930142089219,720579526677169987,12408542886281974068,852409274533126,235031618522488372,1213214325586526892,217598682063700741,3746998210264773632,1215184649115208083,217584461426983685,918092260000512,4827862120614212618,14146369647187857411,365038083765239810,849994986029059,12969894452]

def w6_60 := unpackStates codebook 96 [217598724174774535,3746998210026550272,218216774280479627,264643695662547712,5836682723267183365,3746998210265494528,1218280873859025303,231945930121675525,405944091072086784,11183563788659983109,3747040322136507657,850210251291192,218216774280325443,4414372072801059584,4827862110539284483,4827862293473657667,11696411449898307587,118028175787819009,779905932153344,5908746153041780050,267789356838683032,1900820725655210593,797210809466952033,204408115071501056,5908740317305111301,22799479964041227,523261994674024500,22799520412925955,4193977165958673204,5908726032243884860,16380155211853922338,236512648409251841,239045922560951040,218216774285935360,237920022655484672,19511934655349504,747908701309913426,849995304801889,234750143545913396,217587515155108096,365061173504328192,4827862121560932355,4827862130264900420,4827862362193134441,918379972200124,216613974039539011,17541608778187520,38835094664018]

def w6_61 := unpackStates codebook 96 [3099781010555143,6997293100037051730,184472841310593290,6990137894058946145,455175072080355609,849995405465937,10102699877068766516,6989590203681932547,3746998210275783797,183860334447366532,4827862130264900357,180482730793500675,459648650960700165,365221704053625441,849929991094275,6989590203681933123,4827862120612574218,5908802989467894535,849997787826688,234750143545913908,4755804526607545344,849963780407299,217584203728945986,1900820725548401152,217584465722078561,918092260000512,3746998210143400970,1264442770039574923,217584208023913221,6989675682389508864,10174759615839428882,3099811041707267,16528520012271517777,4755804526592275457,272243493095669763,5908790894839988997,22799485416636427,10395152377835029812,848334474445585,217276979551094851,11836304258657108736,847441121248009,217504578458042435,5855523953424679680,4827862106261094403,863800651678591,695598334782578755,3]

def w6_62 := unpackStates codebook 96 [218890796366299399,2473039158330606336,12196592228765745920,863809241613065,696442759712711235,4827862106747633667,221137364876200363,12412765011144098560,851796218086153,135181656150740803,4827862111277481987,848746791306072,283518968877320003,4918775232166297603,4827862127920480259,217448503365011885,13421571327456658176,855068983165713,333340039755444291,4827862175265783811,19711232714146473,2328924104708588370,217760764669809152,12989225763314287360,855103342904073,13277456543080625730,5908726375841268486,4827862175416778784,216922936806933448,406805008683188992,4827862175483887619,221182444852941259,14862723208436335360,855107637871377,233416423023163459,5908758247671747072,4827862175567773737,218910853829953977,11980137971942703872,217475991161864965,14574492832034931456,849764698555137,407367958630349891,4827862107418722307,221192340457587696,17456796593802330880,847359516869377,1286414310897729347,4827862127987589123,929375088477129,864071234627922,1288103160757664835,4827862118978224131,221207733620376255,16520047871310185216,847449711182609]

def w6_63 := unpackStates codebook 96 [221210765900906759,13565686515618562816,864109889323782,1290354960571679043,4827862176003981315,2328924104708588355,218069727437214208,16880335841363378944,855159177478929,273104394739032899,4827862106277871619,218922948457859524,17168566217515352832,847183423210257,1293169710338443587,27306413307068419,705449958966538307,4827862128054697987,218073025969590772,17024451029576794880,864178608800514,486742802551131203,864191493726467,210898424885971523,4827862141224812547,221236320922702332,3261450568333148928,5908760448578158595,15659578866539823136,1801530011594915842,849528476993106,1296828885035576899,4827862178537340931,221383655480824450,12556880199234634496,15078923466532979457,850645166850825,5908735157925534019,5908726020806220032,23080960410124299,22799486077977369,235949697814137667,6991382168744251648,221394650972357280,10467209972135379712,23081018185483009,221396849653080345,10467209972135510784,855232191922962,459648984861076547,1851855457]

def w6_64 := unpackStates codebook 96 [216630200459591943,6996623848284836352,4827862178839331301,15439184295448741290,408493859845178121,5836668423127629827,141125729257677056,1338503674294174531,32459782586913280,5908728948778364754,5908724778365094364,5908733557278245270,5908728059720107716,10831720096197640226,10975835321703464978,11047892847726559250,11192008103867580434,13209620736963117074,16308097217595572225,409073301740191745,712503326054437376,9097359286161920,1371443188375634,1600141606953554,494032908296530,1343570225428697170,1344133174059749888,713066276274590208,1345259073966789120,1345540548679651840,713347751251628544,488449244859945472,713629226228535808,121405875229446656,1347792348757840384,409917726210413056,1349481198337085952,715036601112809984,1350607098525602304,1351170048209474048,1351732998432707072,1352295948386259456,131820449167856128,121687350207533568,1354266273074991616,1354829223177245184,315576832]

def w6_65 := unpackStates codebook 96 [327640192934740231,1355673647887503872,273683837631943168,15289808862466560,5299998234432338,5301097745477458,5302197256899154,800796653573970,5304396280361042,5306595304200530,5908727050402807378,5908743444292962801,5908743461472834270,5908725749027705568,5908727930871089651,5908730181433955043,5908725753322672869,5908733660357462516,5908733664652432105,5908724507782152675,5908728974548141773,5908726771229922030,16163982028915736654,11984641639777959940,17821306686637473796,17893364298727686153,18037479500409864201,18109537063846150153,12921390362321354761,18253652282573979653,490701044952727561,720103150475039232,720384625674244608,266365487999832576,756694897378415104,756976372442747392,111835725883920896,1405494718746153472,12921390697605583104,15299290913446166531,16236039690448404486,15731636532199686148,9750856163214360578,5908829384144388106,5908727054697763723,10111144119881564229,10687604890220494858,19]

def w6_66 := unpackStates codebook 96 [117941335285301511,192900519048204800,411606576233206272,5518801049768448,2971232606260562,5908768143274247762,5908730228678595486,5908724391818037903,5525398123280395,5526497628968786,1004206304764754,1927796072097362,1374741723326290,5534194211203154,1338457838503250,781005444328274,1928895583727954,1929995095355986,806294211769170,733726443494482,5908734330372533857,5908728085489910926,5908744397775700882,10543489769197802426,13497851062665740298,10615547356429549587,1423790593386086410,1424072067176485376,1424916492104978944,211759342617383424,762887347016913408,1425197967121601024,206692793190994432,1425760917088915968,257639763975754240,27304826722865408,476440722249042,477540234223186,1611136722460498,5574876140247122,5579274187952210,27307008558559569,1935492652502866,5581473210143826,5583672234464594,5586970769348434,81]

def w6_67 := unpackStates codebook 96 [13979176563401556231,6995175856227901700,6992570013452427621,496065646910570980,13069749443733216865,11124308211457351939,17609377885303038218,16672618966562529537,16960933746111439123,6995195647146352915,496628522775808670,17537320355688200801,6990871267938427155,118326188486757023,12349163341461321313,6995208841305940228,6992508040035501228,258500696639343269,7015870839611753825,188694932781860581,188976407808929889,353076300820418145,1483198504112346465,12565347071445886817,6995383663937937666,258782172203256493,11340349693421197921,6992593103427100948,769940802504820155,15015286821850620001,6995393559376453891,6991201121706729750,6992598602273063889,771629584887122612,771911059259876193]

def w6_68 := unpackStates codebook 96 [13330658217060204807,12277116776899305731,6992602998801981716,6995405654171804021,413593413923965624,12565347170229786977,6995408952539832596,773037027550631088,12925635161894861665,6991203320731033876,1492486990143231157,13790308788358265953,6992610695447404805,7020655567905555656,6995418848144941421,6995419947918755264,1493894374589797562,16888802881226194017,6991536472754905348,268633791942169791,14006499136888946785,6995432042452443412,7024596217613063365,415000857526994369,14078541531036419425,6992616193005871365,6996730194969035253,1497835092966446279,14222654365471394401,6995439738712383754,1499242467933885644,14294709468428291937,6991209917535969546,141407137248117714,16528503971754199393,3038367355724033]

def w6_69 := unpackStates codebook 96 [15204155662046331143,16452042312407732483,5871375707085820417,5843809178322886939,13430044569426264564,181360419977912579,5910334943164387610,5913793342286725540,5837115235607077130,8093559385048830555,7161111562270957842,1297791311681779041,6990325847341381714,771330914600205393,343770433566979409,14290207187086784081,1368076029088004,5908735283603469122,10827497937202977024,5843808645476780801,17541608780219238,5908761546205032786,1536290471507134974,6991382168744251648,1900820727181935264,4783193385997506913,1801442880024218080,1801530011438659395,4539072181708099,5908730181433966162,815714503467597859,1006405328130560,747879361012939090,1828771927911630433,11619850012984480337,7537295361]

def w6_70 := unpackStates codebook 96 [493702229524743,12705217505997636378,11696411194453786625,2977442315881283585,807393722847744,136622125340622930,4827870907773182801,548939772395951,3186385737657411,475276786127938,4486429701083513625,11692189065691660329,3099356900687873,2954822338692588355,2901190421059228160,16308097248598890752,1536290452336148484,6989675682236158464,6997011702638600458,4833032002775499289,6996730618510835723,10971613124490297846,847629833011201,524726531243871795,4846717637893488643,4827862128021143555,446415729853229,2545097007081459794,3186384811545088,7018403723290350930,1324346779165352202,5843808660129651297,1900800530677773158,522474731430133299,13349513734368985091,4827862387962938121,5908740317305111341,2545097007081456048,3186384792998400,6992508025432970578,1324343714126389597,425794145]

def w6_71 := unpackStates codebook 96 [849626169344262,3746998195674354273,911782902433617,235105272883427907,3261450568194999040,4490651847216005123,5908735157927629312,8097765016722276373,6994759840251840097,1153767768657060122,3100069611983104,3746998229966979153,918092259984365,4755804535134303242,12192197815939694595,218145070623228681,12336215216026239488,855060124795657,256480878438822963,3749809653748335367,218216774285918688,3753294035037668096,916992748356311,4827862130620633697,855129112707901,218922948457874243,1153839596869337856,17541608557269504,5908730202908795730,6989675682478555147,6997011702638600458,9742130431883359001,283501455577449220,4827862130402525187,6989590213127962627,4755804535215567890,852163072098307,3754419892045252659,3675026356728693919,507130170440878510,6989589940081459203,5836677224629613593,4827862123302827008,218904256760187315,4827965466082689536,3750630523733]

def w6_72 := unpackStates codebook 96 [911525238014215,14574493235763586626,849764698555137,192321076422897987,4827862127987589123,929375088477129,235105272882970691,12484822605049840384,855163472446209,210616949909127747,4827862141157703683,218935043085763309,1801530010954973952,241297722370534979,5062890419023069952,10467234564812111875,846212760601345,446753915470659,5908760446693072210,5908724597976466113,4593760123093029,1908004861701970,752418140827474,1280183722160210,5908782436925557842,14146369647187854040,12849332693859696642,5643573298908495877,9941784186147328,447853420478290,436858304233554,2963536024361554,5908724370343216466,2977442476819743139,779905932153344,1931094605880658,5908746153041763154,9462625778271387721,16019866837132115970,10975835257211846658,22799488486866945,7018403839523140961,6990699744100376919,6992508040018723236,497472963880182109,175713]

def w6_73 := unpackStates codebook 96 [13258600631612211463,6990325910283968771,7161111951799574806,6990036740515893857,1900920782958166671,13430018516065765729,17681416383922725123,9683022436388921601,6990138993192100098,5844354018316452325,4783756707615953254,797210801864835106,4827904164405203456,850627720183819,4755907873442215475,4419495826893710083,4827862106764410883,851847757693763,9010785552641347,2545097007081459794,3186384779170304,5836669048342975826,6994759851285569792,14425874169945743642,847354953466627,3677752060351350369,237913648868297143,19511934655349504,747908701309913426,3674940614353557089,216719462731284938,217281313548339712,216923971899162635,929103586003456,235116491454808899,13781859297596883712,4827862293473657606,2545097007081459715,5908735157928022528,22799564683609314]

def w6_74 := unpackStates codebook 96 [720579569660461319,1828771927911630433,1514058994430257474,847445147799808,720579250728732257,235088780209013043,20637834416357454,5842964263766523986,12480319005336482587,847183171552001,1153770916867891466,848480234918144,9958314196213099572,2522863434060530436,211155934062334464,10903777982879563779,20637834416357377,4834157947235532882,3754042760632008782,211162423590323364,21958353935925251,720649703775666258,3747070769324176409,720666100376404825,334958531980826209,3749809991931482624,20620242292245693,4762100351568660020,5842864516192340480,3749809652650554390,117150807866149332,850653505781763,32373140067729930,5839586637058699074,114352507918762523,747879042182679040,720613611537751362,123641225004892483,17384749983072256947,4830780204295131139,12484833588493176357,4758616094834032645,117447677632840927,266646964208157440,5908803327650779648,20071914240]

def w6_75 := unpackStates codebook 96 [720593545484042503,5908798590016493153,14358038604528355840,12628656347634860038,2788645130010625,752353716580418,10106932983894131466,4827865059416473604,720666100410811340,5635765693930139203,720666100359451136,204987493274742595,4830673592993909248,5908727827791892030,1945645200207642693,1110790587353697,717552326352749635,117729108199621120,4755808685149282560,21959108051600818,5908761530149240914,5908730220088656279,493515794317180968,747879361013961216,1828771927911630433,1514518181396598082,6989589483234545920,490401977364595206,718678183477002752,205268925468525056,18177091070503029248,2540593182694047753,20637834416359121,1612581553762795601,7156608285105265489,4755808693738849617,4755806322916591028,4755808698033504663,6989588327888325250,4755806211248906506,4827864166062621619,1310901495923418,417769766978]

def w6_76 := unpackStates codebook 96 [1111619174400262,760072597097563459,3186384793063936,181376538988516690,6991382139575011937,108722017781047570,118011682616590848,15799482914237842321,4830780204295129858,720587542210674728,1924428984232259,5908726632604174945,267789471449219145,1004137959459425,779841507222082,206394825287746058,1282041752783360,10467220955431192914,5915983567519754,9462626080948158545,6992508140043501570,1932125773300726,181078570022226243,762887346888659456,412169525906002432,6991382168744251648,6994759840906150574,180991280188842266,707269612294656,352479281559040067,720579094010028288,1006340902598722,10322824291029631754,4758615971642671108,496047998956037376,747909047994529106,1900820726326298209,6996730682928327265,258219250937889994,10835953184356325201,43864323]

def w6_77 := unpackStates codebook 96 [284852689349902599,6990048764531593482,5910036975575978250,13209344320194872246,10763896289806143747,8097856276242260227,268070841971967585,11556522475533866849,7016914300351504642,11052244020324557665,6992607396912324865,7020655532740511166,12637389645984457069,9611099835901567234,6992617292369846530,6990297322829275417,777259071754535890,10759385191165322593,258778110425977091,7002541419928711250,12561109901258936598,10903507912345515522,5910336042626863363,5837737488865559200,10331559228360164304,193480074931888386,115511502081000801,15231459616849299041,5838047551144677635,115212346423575749,14362267001622804817,5838012366888915204,5838285047677912813,115493847153312970,5408723486289]

def w6_78 := unpackStates codebook 96 [415457078543646982,440018391248654929,7368479778100288081,1297498771094327562,1878654581087472194,13718881464535292257,114335023019012869,2320209228715985408,18577369421971491,18869818741502986,3674975786075625738,11579176414871970,720648508228643123,349068661081770804,217641171923501829,111223297781609216,2601392086947922693,112630672665149934,1900800865620132613,230528012741928529,1379831060719861795,850206828528389,3977804383844401972,850172468790021,523261994621404468,4846717637893488643,4827862128021143555,5908740317305111341,3186385289871422,6992508025432970578,1324449033749029126,5843808690345417313,852340555924067,362785115882914611,849934167638019,850064250053914,370461862950798644,217601190074646531,12192370104171901952,217640853475362054,374924681951196160,4827862465272349447,4827862387962938173,894190716389056,5908740655485551427,3186385289871422,5908726642380903762,1465]

def w6_79 := unpackStates codebook 96 [6989589942242640134,6997011702638600458,852340556972569,9855141763306803,217581987258040386,2594076705469441024,2673274506499654086,13057061232622883859,361056752155952385,3747006998427992067,198232050933869317,2905384855691001859,827184932147712,136622129635459154,4827870965012636226,3099554217525259,720588048766206034,361319471447146563,4829269285601807107,849933882359811,3746998211089447461,360813695662228229,13052839108995449645,196791802320323841,217652883679281925,140180044535627816,3973582418077745155,2883221853776769541,11262319172658432,793539690914906931,216720361354762752,505851215750578944,11262560468740099,234750144216691252,3754313252296406016,235088780342788800,4827902794649567272,9656563749168414760,11262304586039297,1900800566078999378,4827860660290782004,5908766761418762277,4827869680800629169,4827903048418338870,4827902932454221902,4835177502125588899,5908730241563495208,16019866916080322266,459660048701915142,9674322854390338145,1873542813034020865,1900920782666599235]

def w6_80 := unpackStates codebook 96 [17654122646889300231,114915457805402625,3682255692845292032,3682255822279737384,514845333246509067,11262516649263917,5621386397261761347,226316877067124776,3674981427578939470,1876312242870943784,4755804526548381974,3602883021942030339,375771299845636099,9517513400489541635,1592692070907445763,523261994674036233,150629794525085699,2028027221192475397,2666134561406256386,916992748225068,4755804526538850853,4755804526835138563,4755804527623667715,849941919694851,850159583888194,850172468790082,852143858778946,918379972214083,31247308712783171,17461018972932542546,3186385289871363,6997293100037051730,6994760023083999498,3682626289757085978,3674940857317851911,3674940788598375235,4486148248641236739,9924192018514432,18295964787804994,3337455743993453393,1824376011837477457,217582384140589889,218148613144385024,218199207813792512,846744238888192,234750143579357733,418048]

def w6_81 := unpackStates codebook 96 [7134551740859482374,218199182094229299,230528018905576192,202403640953143331,9855141763286274,217582371138306113,217582363806664192,360908106828744192,852130607202307,3753193936580313637,150629794521088542,217582476900434693,360899457568686592,850064258170883,378922493307851572,849951096832003,376669593982547764,852143858802947,911782902453571,235105272882907715,2306761101476184832,5908791233019400704,815714634207069899,1006405328130560,1324346779279360081,2324440497204042337,240154230278009600,230528018840957696,369616269793689635,217582368118341635,6989589941726942464,9013403047237464586,472619601411376386,157377591819568386,218145405379019525,2666134308038386944,916992748356200,154529775216634917,360744490853664531,375263318614605827,3746998219682611203,519941456640017085,852127974162435,4193977165957794612,926910649467655,15203235040266051,6991275823726763090,3674940904569196822,218145169407476544,17384739000489030656,4827862387962938113,894190716387970,5908791233019380547,151699587780]

def w6_82 := unpackStates codebook 96 [111748894389305607,5836688559004406272,6995885751192412416,3682080936283758866,435160601757584643,1591548673359222369,5836677224668988135,849931105277184,360854914831745842,253913520096153603,144581475495511298,17455034853951237,1513212804252172370,11751580290638808466,234750144585990659,233348261904061952,145140023107469824,360852655678948101,3676626159803564807,4755869389964706567,360902634469983744,217582371675111427,849931872900608,217582368135118929,217601056369481216,626587487464403712,209440472467571247,401998038278800642,360876367824487682,849931550392323,217582545619911490,3746998210300880128,217640853475362114,374924681951196160,4827862362193134343,4827862293473657667,5908725938006265859,2545096782171471934,424763680182784,22799564683610962,6991382168744395873,1828771927911629269,9855141763286835,4755802865467934018,183523891826002432,850150993953541,432435725087212852,432348884271073302,432348884271081750,849933427152662,5405784102383465780,23081180073230339,432357948447412742,25770002228]

def w6_83 := unpackStates codebook 96 [435160326914638087,3099545375737426,109236505990083334,109517980966257922,167501826168653058,145476478060987141,16291209049955238661,17011791239559053827,3746998210025423361,237289126263719221,631935537741251328,6204857502123885826,432348885109703426,4755804526556414501,4755804527405563907,3748683753643573251,15203235040283397,3746998511485714514,15203166421254919,455247639916183619,1369745294061803105,432348885110095875,145689783316775731,1585270650837355269,519046454174876264,1586955932435611651,1586955931663598564,3676626158763508189,360854807457955843,183524073186656259,217583005433070341,2977442316617593856,237920022650372864,235031618466431744,4827862421285898752,6724162317086373379,3748683917051954770,929310764434183,455433152337490950,2673449341770081558,1875258974383637253,3748683752801466902,6203152481812873219,505867707804366082,234750144959152131,218199278160863488,847445148197120,18577498840434273,1608090758349742346,18865420694127909,144831065076341254,360932378593460997,6991275485280206851,1612576738695783446,110925424669754148,635312137950135554,197890]

def w6_84 := unpackStates codebook 96 [432348884277854471,1616335994670482724,1586955931663597982,1586955931663599830,2667819842232965634,10386714712720343435,371024727004873985,217583146915725315,361057635461826048,2667819842235793411,374643206971916754,375245885394714627,2667819842235793411,2388321774510342841,361870326436463365,217638513339138051,3746998210027860992,15203235040283397,519046870779953234,435160327752384515,217584186298861138,849934637401600,2666134299563009030,11539636217327190714,280952708738135301,361005010785403653,16655718810891846445,646025779251184899,360801601033798965,2667819843004530691,374643206974472855,849929453240323,123045272522797830,361560264157430533,375210284924928003,2667819842235793411,340360421498503733,850159583888133,505867707804367412,5567293578272768003,12484822606014513155,4827862293473657601,2545097007081459715,5908735157928022528,22799564683609819,1900820725655210593,218199182735972705,120808840157278976,18577498840432643,432348884283106570,235031619696935461,218200307330580534,5910422556140373504,849934234686982,2667819842232565029,3746998210026537471,15203235040283397,217590637338689618,217583078500271616,6431984706958734336,231982958080]

def w6_85 := unpackStates codebook 96 [432348885160165639,901625304778548,382565269875328522,432363170171322371,5405734259858473026,849928949923843,14205767196730668038,281797159387596035,360789506506359557,217590684583329795,849939301466166,850171640947974,916992750847284,2667819842232617765,793535159721985336,376654226543216128,5908782098746966859,4827862130402526720,432348893700292611,5910422556140373585,919214204720646,919410864816963,1324346362547081825,848325365597762,926909819856245,852344950489923,455433152337490950,432348884279305494,13773536398374077235,900525793150209,432348884298966278,3676626158763746085,217584465470685187,849963812980224,3676626159887787270,915017012807347,12120319094286267398,217278014738662153,432348870802146816,10318879243332864308,5404847541864891139,6355711571251101699,852444506882051,911782902458691,198232050934064963,14286262456962711555,4827862293473657609,15659579121984344067,756976372921008130,5836688559004406272,6994759851285569792,6989590213128970522,235031619931943954,7021218871135830070,210263689661407494,3]

def w6_86 := unpackStates codebook 96 [210263688882553095,13272959123915472899,240155357136028422,432348874207921664,406788541721569588,216994380165545987,432435725087228672,139950238080363315,847359265603587,848591111926790,929310764434243,459648649932845830,13849701351191396148,218917386575676162,848592175891968,3676626497985446723,216878891917312970,432348875315217920,3257235027616001332,455433110763353603,432419338884367129,216645795871867417,5908782099119474176,432357946993739264,216904181104377923,4757490070426224128,216613909990278656,4757490071063758336,216630404141090304,432348887109600768,710516534273835828,4829547657217377792,432348593303978018,23080959951877955,22799541864645382,23081180643657313,2324708429769360134,4829547674816677376,5908725749027714576,211461402186129152,4757490063598880256,432348503109274092,475276786452546,14718614604322980614,3909975499933234691,5643573303438344254,447853422137856,15731636496978946130,6989675682478555142,6997011702638600458,204987450438337049,1536]

def w6_87 := unpackStates codebook 96 [432413746917409031,778741995455298,12773059565250036486,4829548002588996099,432350925471219790,205268951071103555,4829547693271614976,4757490408551068195,432347270453658546,19495466442086979,5908725760564347654,793386987751015936,11332693744701696,2973226776241521414,4829547695754642944,184084986956269067,4757490068262946401,432348713562669766,23080963424820035,432350938356142342,4827947861335577155,4829547965058514965,827120607560348,16015651297106936582,432349495247110146,495468552548096067,18865420569428736,3341959112895628213,6991278238874363474,11479963539197788629,267491413625950730,459751239543575046,8093534359325697361,5837384545613074694,6990102709326471430,6990633773405462830,189257861595990702,7016996443165208673,115230422242320739,13790308788357730145,7881702185846202629,268633791942171233,181658546810306913,128353]

def w6_88 := unpackStates codebook 96 [1803128713777381639,15159400596882168417,6992623889439678723,275670701189431781,7932618152540755281,772456900406471761,3337455512999741521,1824259515810735682,6994742658268726850,5939493047885193498,10822999588206680346,3676626292679507969,432351814261014560,432419257277157428,3153425120965401,2595762249320896774,5846805162756145984,846482823839747,2667819842178458630,519039870061707744,240982189612072963,6989589951539316224,720648508734124806,514837871505654819,216719462831751997,3748683753844901376,228896356440408706,241280155909226550,432363170171347200,4829547917813495362,432347270454050851,432368941835225923,8093352607936544835,7953658625109591633,6996730159552338529,5869687222542926470,938038339715694,2667819842193204230,1587046104585732925,197916516816211236,720579527298121731,3892004140284793350,23080954923974734,25774932746]

def w6_89 := unpackStates codebook 96 [435160327634682119,846272388269650,732289124599306,1587046104585749254,1586955932756416081,31247175938080819,455433152338342918,3905471898958377750,114632883880198222,720644333606289920,459815273255430,187518435357242118,4827862864170780160,6991364932772432384,10174495801254170902,3748684037041291265,3753194288818290699,435160601858165013,3676626460184282706,284926542638095104,739159892962706954,6994759920004780381,12637411035144323727,11124200459026653442,6720062584785363201,413013048949867415,1900921880926295633,181939596584715617,11047615567317160545,11119805642368831745,1603895274069184769,432348884263507310,2383818174882981397,361870257716986629,793483538879348739,366509032753792512,11332667022115629,2896659158034228230,511728104917698048,1297040012726239906,5914281702963462,5914281702975494,5913190965805830,15926698697463825429,5836705811971310597,5913191201572352,1735293321699659029,360864204478285058,360852913076371477,0]

def w6_90 := unpackStates codebook 96 [2594078893610897158,1513803365694636627,5836668437686002944,374643215506617088,2684708486834749545,5918890137043456,20570982088778547,5916481011974210,217582373247321862,360855329749532688,145249514809206019,145242801775313669,217313100326507779,5914282039771157,294141440907414549,179339142633750992,2666134287923019779,916992748233730,7567511923521079347,7580402756763189251,1531786982226853891,506092098370540800,911516648080120,245733160883779847,217582373329962496,217584610977646080,504406478309037312,850077140911596,367057689051858227,1514059449176691971,849930273166592,383689975725915428,2666154082504540163,217637331652649986,2594076705981464613,7567494331335246280,1531786982226853891,226305971520480256,3674960682886894883,3392628890517129493,1514059487480447749,1369661645793986048,145244055922541317,288786754805368100,290417330550539010,288787858611963138,110626262967714387,1750780952562566402,216740220309406466,360877328622288917,849931146690563,849931145827590,849931145828102,849933175625735,374924681949741605,1513250170735690601,9013110242220835280,360942269802677506,5914282106880003,14421651919718318613,245733306845562113,5983542899323648,2522899799028729636,18577662351179797,360883922714232586,179303971063005187,14989109445642945285,115692812548506113,6511086858204808450,113159537758110212,50659923]

def w6_91 := unpackStates codebook 96 [849931146123783,293884064992395812,150593605076190466,849931682185989,360855325923989767,217619748074422275,370423285686798080,145243068164407299,849931682185989,1585270388878049557,374924681949741572,217582712855209219,1513232577460966656,7567494331335255042,1531786982226853891,514536347675927552,5949470906782979,507218191505233203,2599139947916231218,4540135329316012805,3171684226882142724,217582510639613186,216766535664993792,8216536058129687552,23081016860410372,145243123829311250,217582373569561349,360855352314888229,14412088908760229123,133441159258375425,145265277289169412,2666981125230101796,504426261012157696,4760867824854172209,145310365168107541,3244001323162534661,575059974544293891,321733595012334084,217637331652645634,1514059406730727936,216873188267525632,217619748077242112,5910411719934817280,154248300156014596,432368667712291645,849931108614587,9225060976960012821,4541598839471407617,374924681949741572,217582854337471747,217582363470069781,5914303714558620,5914294554561798,1513232577459717126,14993890547368855708,900500073808385,2666134287006110986,217637331652645634,6355430444117327888,230528018931712003,400843499534155811,720579457957692674,2666134299452055062,217637331652649986,20551192594677797,1585290171497157653,849931108680156,374924681949741605,167481631584560387,217582393502334979,370423305872998437,360852917690171395,2666143096900943875,217637331652649986,37]

def w6_92 := unpackStates codebook 96 [1513232611870704646,9589570994525372804,130910053695029761,360891602123948588,15354178518581773101,360890502612130820,846745606356995,3680110498193670692,852340555055561,1588082102071657267,849931107369452,17083842249447703077,154529775703174145,1585270650837337380,4755804526546631964,850077143072771,10417895020430146,10418091716733235,221523349661029698,7499900844703420928,144639745317995266,156501998680675587,217643937882440453,254759043229627136,156524353616545026,4827904232705426724,4827862430912611079,10417895021084675,8796966034491122725,144831060341228290,211672503100131587,5914281711441152,1514093482497738020,370423274986143817,1297040013013614595,850077134946838,2671286666735584564,375263318610613028,3746998211092676611,375826268564030649,3746998210958458883,911782902433541,918379972218179,228912823395598147,17541608778187520,815714659976880978,1934393141973504,1324346779279360081,3674982659804699233,3674940926037328647,2388326173613499139,361585548831228677,1297040249236815875,2667049071669740852,852345151836672,15214305275323560978,216629234059510529,10417895257735189,12969412132]

def w6_93 := unpackStates codebook 96 [360788256553567239,2666171674305757187,3257228589460161007,2666171675074110723,374924681947498295,216674499322455299,1531806614737335296,2666148593127465984,374924681951183303,14421651920739369773,230548213747352833,849963578034688,4045358378254964516,2666981151620470019,230809495553188864,13773133651708608528,217207577175720705,5914301804314697,13128837497679709477,7580707176507992321,5839568928640077827,406787525174776070,3746998230252191747,7012416129501299517,235088780208692019,3746998230554181669,1801480820643660589,13633240509295270195,2666977127487771908,13187441385786065664,2685009595427988737,17541609420881936,5908808825204686674,2905384738939338787,5908746153042334208,6992508025432966878,5843808757415567622,334746315171643929,4577344217957120,716989760016896274,118011682635334144,445350577963413,5983553787697986,7156608285105265489,2976661444923970,445585677784130,114334992947058755,2680486293983658005,18577439197436160,18]

def w6_94 := unpackStates codebook 96 [1297048856114103303,3681994245449842755,5914582887437609,239011837998481444,5914281084452885,6351201464744003876,1514058981276914947,15794968332765438976,10418066819121924,1297054572633981747,5914638722012482,9855374296481858,5914604362924098,3253006396089999908,2596888487324951811,7999276946784847037,2540593475421929493,1597809606279680,720649608884138762,11687685548179141394,3674960721541600513,491775486265197734,1513646199957438976,328255898294498048,4755808753116446741,13277174662233718857,118308666628767749,5842946644019055185,3675388445679747481,807325002800201,10382224655119155266,5983542546990337,2599984450121311765,217616531511575301,365660261316689941,1878564282631719683,2594117524797588758,5955174021997827,2522038894040582406,360852651115549955,360852913108555011,217582579459948547,1514061605401657365,360902623261377024,217582712603546883,5914282105898496,217638585768871686,6198648534242505728,2594642932741113090,850077107291445,1298725555513005574,1514059625271526978,432348884267177216,230528020577453333,2595762249874538517,233382363881735589,15240344314909190,15240344161878098]

def w6_95 := unpackStates codebook 15 [3748683898796966406,3680010726355107856,438259404337321270,5967049956495923,1298798614180942173,222090354046994197,20570917763552547,1587028512399700742]

def w7_0 := unpackStates codebook 96 [360855322618877448,85593681743183875,4684050376260125188,145281769963586052,288521089737294597,1657328313594742018,5908726031153627434,360881723666792451,360908094803410947,141590709433139203,1657327982915879216,1657327982915879210,3746998210015792129,360855477103559938,145242204523659267,110347096233607941,5908726031153627400,360855323207467011,375771310130135043,578712565090287619,5908726031153627440,360855323190689795,84186306859630595,934584934269444,8143358057431240982,83060408524689664,934584934269444,849931146297623,2738277633938817121,239253743172977693,849931146176000,4755804527637037906,217582373605605379,217582579359109632,145254445331202560,158751901125444357,1451847943865762565,934584934269444,5908726031153643814,217582374259916803,146653024121737728,2176646009164137221,3819056134732580098,934584934269463,239253743172983861,5908726031156262144,217581853546446851,217601339776258560,217653016822764032,217640922194858496,217644220729741824,218148896566891008,235122865072853760,7999328622658540288,7061712806345728512,6018726841417763,464163717503844449,4721]

def w7_1 := unpackStates codebook 96 [849931145381896,4835565386818416922,4827862362193134343,4827862293473657667,4490651848537042691,5908735157927629312,747909116551299093,8962473737666496097,360860975119800673,360891602127945731,1586955932435611651,235031619462038020,9730027085181943829,849931145392130,849931145390871,849931146625303,3461016326603146277,1657327982915879210,1585270388877951275,31809992411840785,849931145389847,849931146297623,217582373689491553,145255544842834432,2738191894575055621,158751899833730072,360855370366714629,2738191893487943683,158751899833730068,360855597999981317,2738191893487943683,298926438235636799,150647386707132958,217582477168870149,360899526288167424,217581875021283331,4774941517889618944,850159852323589,5189628912455727684,4418875672388370435,3265954168788156419,7061645959529431043,9959377371004944,27303164579416930,1328850447627282033,6996747756923591281,236512647742640742,2522933883587478272,360727998346842624,849931583946755,294429422759772709,360891602123948574,2236037306559500291,3328683672577]

def w7_2 := unpackStates codebook 96 [849931145387783,504406740268418883,849931145380551,145242261918521969,27306719175574277,4755804526546780438,145242261499084803,217582575071331077,217582373218680929,17511965689022391296,8142511446329393410,145242367931189266,145242372563796741,150593515267556101,849931950621445,217582373220067848,217582373218358784,360855323140358257,360855382632366083,145273137035018243,947444785868702469,217653824327057924,849931146896896,291649857364754996,217582579359089922,849931146634752,2738191893484814630,298926438235636799,2176646007872422583,360876436543964418,849931551440899,217582545888346962,4899919714907731200,217640922194838850,379428281578570752,852477994009581,918448691690835,9573804225539411,2549600606977265762,6989610132330734080,189275456829812992,1833275596259549553,218216774805643617,720666100920173312,360891602123952948,365638211319758851,4827862361156354051,288516064625562883,934584938333442,378867534872696328,3100446881441054723,31809992411840785,849931145389847,849931146297623,217582373689491553,145255544842834432,2738191894575055621,158751899833730072,360855370366714629,3320046682115]

def w7_3 := unpackStates codebook 96 [217582373536082696,849931149583872,2738191893484814118,3819055804053558020,150647386707132958,217582477168870149,360899526288167424,850085734055939,378940085493896004,4899919715516022787,134832303460517178,4418875672388370435,3265954168788156419,4495155446844424195,7061656731253957120,464163717049810965,8147699347778418801,4594186411667738,218216774280273731,720666100920173312,113475097595291188,217582514934580482,1153771435753604608,72562304236212736,27303223115448836,15494634865862837059,17454768599597315,360855324078899297,141871086470957827,31809992411840785,504406478309032214,8142511446329393529,459648649937429510,217582373217350407,747879027113095424,360855322769920007,360855322853667075,288530553849184259,288536042280256770,83053839892284674,78250528907526660,31809992411841186,8143459225352539940,360855443364405504,2666237646275113219,4755925464286102541,145267635181912837,217582575071331077,217582373404213345,27306392787550321,31809992411845669,31809992411857189]

def w7_4 := unpackStates codebook 96 [217582374257496327,360854789978128497,217582485742055683,8143358057753346161,31809992413426688,360899521999340369,361053239744950531,8143358131502608643,4827983058328240896,376687188013942071,217174459805626627,5908846968931745905,8143426570689774397,238972740611953152,8147118380437127521,8152466404998537472,8148525755321245952,8144321265805582592,6992508133345751314,4762944846846648582,6999441827872965383,154541105390572032,294148295725417221,11603524856884430082,849931147215106,217582373821219666,360855382633416704,145273137035018243,947444785868702469,217653824327057924,849931146896896,291649857364754996,217582579359089922,849931146634752,2738191893484814630,298926438235636799,152617711544107572,217582455694033669,5908726031155213568,849931819876355,1388234598107906613,850207096963845,376687186168592196,28931]

def w7_5 := unpackStates codebook 96 [218148613166016264,233434015214162688,228930415585612544,4611352303981312,820218234102890082,1006474047611392,1328850447627255905,2328944165551938161,240171822464058112,720666100920173312,158792568845705524,849931698963205,5914294554465798,1081148443697741906,2666237632081887748,88109364342489604,4758740201134948868,288628429599866883,154536844615419138,72591991149429509,379146806598173709,849931147739139,217582373217359623,1729665900981416192,360908094798365188,849931147739139,217582373687091208,360855477103579648,137086010294140931,1833246536285422593,217582373244633351,217582373247194880,2090155210518364171,934584934269444,234750143545607205,217582373232449280,9855210488922147,360855335236730961,213383322741521923,27303085709853711,9446018756401824805,6989589941722550017,298645298182574592,1657328244875265282,849931146298019,849931147739233,1153771435752355607,292455567794921728,298645366902031618,201271199806981378,2738295226119815684,27303085709853725,291931333649761106,379147210241279234,145267639475830787,360908096375096069,3]

def w7_6 := unpackStates codebook 96 [2738194079992971526,27303085709853708,2738277633933771316,27303085709853716,6989589941722562854,849931149452800,217582484939210849,360852742098411776,360876436550123523,360881934108262403,5836668767800721411,6989589941725181184,6989589942007641344,6989589941750219776,27303085714064384,4900023047257667396,379428685217989946,233434016785629959,6989590209369235712,27303085674943232,239535621792804179,9959377371004944,27303164579416930,8144321265805800817,4593868852588818,815714634207084114,13069727941499638272,6994759851285569795,5836668446797553946,720666100920173312,154540758437733186,1586956202263184133,1657327982915879627,893924462035633,296397119411979090,2666134630125733122,207753821630562820,239253744213361156,4396922827460908800,112333804530696195,239253743206728196,916992748372736,217582373687174167,360855477103579648,145244352645890051,947444785868702469,934584934269444]

def w7_7 := unpackStates codebook 96 [849939888144647,360855421906322242,360908094803410947,291649857368752131,3746998540694652162,2738192155444184322,239253743172977684,849931149583872,360855589410046802,2162895502542241795,3819056134732580098,239253743172977044,5908726031154885888,849931551440899,217582545888346962,365638421403881984,203862649984909315,4774941519180202757,3982307984762995461,4198480766876779269,379428282866598661,5980783867068416775,5980783798348940099,7061646068492013571,3203977476964414,8145447122494297442,1905305875893088518,4414372072759957873,3261450569159737347,12633159973501861891,9941785183911937,22799564683610962,11052135168472058465,360891711076589825,1586955932435611651,1657327982915879672,850171630191353,289349777773233475,217653824327071490,378867534905612032,16363547784047165443,4827862120584711426,217582373821219589,360855374072715008,298644963263184899,937254596626285826,217653824327057924,1657327982915888384,850004126466811,937493190649513283,217653824327057924,1657327982915888384,849931145483277,145267639470720323,773]

def w7_8 := unpackStates codebook 96 [849940071645447,217636232141013556,849931146110464,217582579359089987,293901657178452736,850210251277570,4827862120584724774,360855589410046725,298926438239895555,217653824327057950,4827862120587539712,217582455694033669,152054761590702848,379146807889888005,156558361222053891,3819055805143974661,378940085493895938,4899919715516022787,218148896566871354,235122865072853760,1153857189055386368,17559200744825344,820218380131771234,9543409501988020736,8147698948346900738,4827862130266566938,23081245818757891,4770437918262244362,850159583888133,505867707804367412,4846717637893488643,235031619197665283,4490651791046869008,5908798929602040320,6989675682478555147,1324346779279360644,852340980652641,4755877356275696435,849931869161984,217582514934580531,1586955931665827328,1657327982915879572,849931816665779,142451627033690676,239253743172983812,234750143545619456,360876226123601664,1657327982919024643,849931146887561,145281769963586100,849931682185989,849931146906647,850]

def w7_9 := unpackStates codebook 96 [849931485839623,217582373821219650,1730143217741152768,360908094798365188,849931147739139,217582484936916247,15570914249625711616,3746998210015795201,360855477103559938,145243871525666819,849931950621445,3746998210015792166,145263241424209154,849931950621445,3746998210015805734,145310520424203522,849931950621445,3819055804055421990,152054761590686231,3185452325695128325,365638421403862274,849934203224067,375843860750090820,4899919715566354435,911851621910277,894259435881299,752486861243219,820218234102890082,1007573559239168,1328850447627255905,523289955270751601,23081098468851715,2666134299448583434,152037169404641815,3180948725799322373,365638352684385538,849934202175491,375826268564046388,3746998210958458883,911782902433541,894190716404547,752418141766467,815714634207084114,1007504839758336,1324346779279360081,518786286922855777,18577498840432643,217582373242934794,360855588822718208,849931147739139,217582374291218455,1657327982915888384,849931146625791,11175401013312095269,3746998210015792129,360855477103559938,1657327982917976067,3320043539548]

def w7_10 := unpackStates codebook 96 [849931285561607,2738191893484803110,158751899833734916,291610107777647365,217582579359089922,849931149452800,3746998210018411558,865478477565068546,360908094798365188,217582374293471235,849931548239360,849931950621522,849931152788503,293901657178440244,217582579359089922,849931149583872,306005081176998452,217582579359089922,849931581793792,2032530819796571957,3819056134732580098,1369715510840984108,850207096963845,376688285680219972,5980783878649151491,5980783867068416775,5980783798348940099,7061646072786980867,3203977476964414,8145447122494297442,8149950799699931485,218216774284362521,720666100920173312,217637331652657716,849931583946763,2028027220169201445,2666134561406256386,1369697918654939692,850206828528389,376670693494175540,4827862374041255939,4827862362193134343,4827862293473657667,5908724567911698435,3186385289871422,6992508025432970578,6997011702638600541,218199182098314009,720648508734124800,850004126478871,365638352684385603,13409186428491071491,3746998210017494017,145366526797743362,293861980605776645,145310520424203522,773]

def w7_11 := unpackStates codebook 96 [3244001322825548040,252508342932602883,4694439674549240852,145282869475213828,850210251277623,849931153118231,2738191893484814630,298926438235636799,150647386707132958,217582477168870149,360899526288167424,850004129677315,4774941517888468292,850159852323589,5838147258797079108,4418875672388370435,3265954168788156419,4495155446844424195,7061656731253957120,8102268685070172181,1833275596259526257,5855523989132164690,235031618560131075,360891645028335651,5908790894839988999,3537296045328500224,27303141511070212,22799541883699749,217582484936832023,8581046152969991168,302610888782053892,2666237632215975170,1657413723498939650,849931149574886,2738191893484814118,379146806601843204,360855589864538115,360852913077485571,849931584995331,2032530819796571957,3819056134732580098,1369715510840984108,217585127415350021,3982307983475491840,850172737225477,233434015209030980,228930415585612544,327744625299378944,7061683119534793216,8142614779272495115,1328850447627256820,852409701177969,2668946081360053059,4468488922611516674,100684288]

def w7_12 := unpackStates codebook 96 [217582484942094600,217582579359109632,288717558587277824,934584937940226,234750144485327397,4829268391653021440,360891602128994307,14922395904307626819,6989625117554902017,305988589039338240,152617711544107645,217582455694033669,5908726031155213568,849931819876355,13493910396478882357,217653016822744322,4198480765588554752,941204569064197,911851621910355,894259435881299,800865372865363,820218234102890082,752383029360812544,1833275596259526257,523261996070798945,23081098468851715,1586955931663607050,8142511446329393870,217582373245949458,1588081832611180800,1905304130323350644,1664749664945373732,5914294554460604,360855325791092833,146652955828879363,13196954297071305477,113475097595281922,145106006966469890,360852913628644101,360883917573980163,2666134299450015747,179340242145575476,360876338397053701,849931551440899,217582545888346962,4899919714907731200,361059019898684738,4899919715516022787,218148896566871354,139984322944652032,3265954168788156419,4495155446844424195,9959376370819584,27303164579416930,20276648675953]

def w7_13 := unpackStates codebook 96 [849931581784328,218216883501560174,720666100920173312,2666134299446716453,234750143545606548,2738191893487625472,3819055804054962652,360909194309993004,9810528852533838637,2032530819796571907,3819056134732580098,217653824327071490,849932472231424,239253743172983861,3819055804056352000,281268268575298306,850207096963845,376688285680219972,846387818528771,911851621910355,894259435881299,7061712806345704275,6018726841417763,1328850447627255905,815742456073121137,523261994619978496,23081098468851715,811210930175423498,1153771435710490112,1369658908053889280,2666134300537127685,279827908342907475,2738295227109541122,5908726031155200492,849931819876355,379146806601843253,360854807560716291,156558361223102467,159033376102155013,4899920045301499155,934584934269343,934584934285892,934584934283076,934584934283844,233434015209030980,228930415585612544,17559200964236032,7061683119530812002,8142614779272495115,1328850447627256228,852409701177969]

def w7_14 := unpackStates codebook 96 [911504199385351,894190716404547,5908791233019380547,815714634207068578,11844748842854863360,6994759851285569793,850004966727962,166674967709287732,4827862451263571219,7504685843051709189,934584934401282,2738192155444184899,5908726271721997284,217582364025815043,9855210488922147,217582371206398033,850077143541248,375280910796657476,4899919715700572163,217644220729722167,4418875672383276032,4851221237790343171,239535218826084355,9959377371004944,1540794071402948962,8144321265805582592,5916147822404202770,5567293577366798377,23081098468851715,8801469634118497290,234761611024467202,217582726009217280,360853716804727040,110941824381621507,11395534708671710466,2673292098685698561,10390930253219465986,217622161777689857,3819055804065526784,379146806599287209,3746998210589360131,378886437006935329,849934253555715,376688285680219972,5980783633836015619,5980783892838220605,894259435864812,7061712806345704275,190971939]

def w7_15 := unpackStates codebook 96 [1514059478922952968,8142614778940514816,8149950799699931402,852409701171701,3749809991928972099,203845057793819562,217583155756925701,850206021530880,361386605644285251,217652732603203587,850210251297280,217581940281180994,360768680109490688,849941902917635,4827862121658434613,850150993953541,4770719393237875508,375843860750074557,4899919715566354435,911851621910277,216879025061315411,1153857189055386368,7061683119534793216,1540794034818252811,8144321265805582592,1833249295467966738,9855210482763587,217583168642482258,850158744974592,3244073873431673412,14427058205476651011,361285519294006529,4899919715566354435,911851621910277,235122865069009747,1153857189055386368,7061683119534793216,8142614779272495115,1328850447627256758,5908740655910296177,235031618560131107,382582810421100579,1153839598443433987,505812187600670976,218216774285524995,911516677518592,4829270475576181586,128409764040409091,773]

def w7_16 := unpackStates codebook 96 [217584460588384520,361285450580688958,3099545696534531,22799520412926049,527765595476015669,4418875674032537603,5980783615499501571,5980783798348940099,15664082721880150019,3203977476964354,8145447122494297442,6996747854476898566,4835002440883790090,5908761208026039047,8142511447305619968,10174777665958134290,13777644242434458882,234779203210511617,217584199452483840,361391003696955413,236444701760225283,239045922560951040,16087702306848326400,846388854260481,135182755662368579,6359927113037906695,523543470829404163,846560921387837,216879025061315411,1153857189055386368,7061683119534793216,1540794071402938765,8144321265805582592,4835020033339060502,238972740612981174,7584906211737403489,846560556744707,216995573293859667,1153857189055386368,7061683119534793216,1540794071402939098,8144321265805582592,18]

def w7_17 := unpackStates codebook 96 [911516648079624,17384766960145859215,847359516869377,239253744213281092,198232050938757888,847183427665923,228930415581391955,17559200964236032,14222930622078264162,8142614779272495106,8149950799699931402,216878956768461487,17096508623362474752,10418067087557378,4495155611641581666,7061683119535841792,6018726841417768,1328850447627255905,23108852919638641,752382625660683033,11043959268620589379,10467210375552369410,117167336795931393,31247309156188163,5908760446692857426,4505486510523073,9097359834349665,778875143327827,7061647352687240034,114949542996213771,8144321265805582592,141424792394428690,474241699082066,475341210692690,4468639912136313938,15587521493586698496,7061647257599410178,820218088801828899,6018726698508800,1328850447627255905]

def w7_18 := unpackStates codebook 96 [17454768599597320,14146372155970515226,12777556574798479362,22045209764307715,111784405143574866,3203976931205632,6989610132330169698,8147698948346900736,10183203470272196890,4995054948960043009,27303120013054720,815996134953592914,7061647365572133573,27303079592460309,1905324394003106417,199655926585694577,187835068979171840,20571119532703765,827253651053666,752383029359599202,8147698932197164657,11264065932917043482,16019866837132115970,10975835257211846658,22799488486866945,7018403839523140961,118326159831270020,8144321265537365601,1905306932455043350,115529094535491441,1617080756769742177,9615495753899250289,12565327211786760450,6990325910167118082,8147681755330076950,655]

def w7_19 := unpackStates codebook 96 [1297040012726239496,1833248676992676206,115230422241244785,7020374520842325857,8143217796662128922,6990120370576622069,7024596187430847151,8149651661743260293,141424693968175514,9683022436387382641,5837198796856385794,455446347859251483,1878654581087490322,2468535552568334689,17469328507027968,2972966193184377682,236495162904888064,239028330374902528,14497931638352065280,218145169407476481,4397540735811334912,4827862107418722307,847183423210307,4507185925270851,10183201859137715794,6001134654324737,1612577155431071825,6139278621881209441,5908761207928782851,4842495513510218240,3257239426987729667,23081099789880835,3677752058614526986,5908761263860641539,4486429661026454016,23080954756202531,266067520298041866,10170046052124721187,815714494760222721,6001134510887424]

def w7_20 := unpackStates codebook 96 [6989625117504700678,6997011702638600458,436789610963225,4830673598677009730,5278792709723670805,5837127260301181440,6994759920004784394,6990342403221684879,5842864515843776793,1824657486399492374,112629579986829722,850086301008645,4761189913041641764,3099545625953029,2883197686567796818,3169892694176512,3602883021940266266,217582362783186947,1585270388881102080,235031618556068382,218199207818952766,1585270388880774400,2023811679670043159,900525793150210,850150157981190,168345151587157300,1369681453327057669,217638585833095941,2667819842236720384,376654226539087159,2667819843272573771,370427666471649933,432348893699638091,235088805928058164,5908782098381276672,3748683754214000128,4827918457737580547,4829547801849757758,4829547741720215563,6991364932772432384,6997012097776378134,5837375818621321861,852276432749173,14361821469418502,292460291978036746,5983542630876418,5914294554467591,145255411700007731,1377029]

def w7_21 := unpackStates codebook 67 [504426260978732294,1513232577509590040,291615772806153474,360874010239763714,360855404206363907,130609066530575619,217582514934580482,360988377333825557,5914294556622851,1514059405941914631,217582363805484544,1585270388885886208,235031619462038046,5987278496182960149,217582514934580482,849932472090645,3674960398647434262,370423457722144003,1585290171550793731,1513232577509589643,365676676728038402,23081039660322819,2666154082120639762,374924681947498551,217582116106409219,4827862550135317760,217584199182324995,5914303196889109,1153833223084796211,3752061791741760000,2667025105696392003,216904180685951488,1171780487013924885,1530734667946393621,1516379367173997312,1532068388474143488,17316903528405532745,22799485433413634,6990341303374514785,218182798372659474,3674960536055054357,145815034159712533,25771180805]

def w8_0 := unpackStates codebook 50 [849931145381895,145242393770197826,145242368000393989,145242372295361285,145242260609434373,288554762153034501,292453630378968322,2095863024480093442,916992748225028,3674940615977864470,360855421637886725,1585270388880048131,154248300206359564,360855404458017541,217582374292422659,849931149448704,2666134299448574998,152037169404641815,3180948725799322373,365638352684385538,3746998211092676611,217644152010245431,4414372072755901440,3261450569159737347,4490651847216005123,5908735157927629312,459660048701915157,518786286922830433,18577498840432643,434034427056755978,90244973060]

def w9_0 := unpackStates codebook 1 [3320043536646]

def stateIndex : Nat → StateIndex
  | 2 => .block w2_0
  | 3 => .branch [335601542] (.block w3_0) (.block w3_1)
  | 4 => .branch [1120711, 344776630, 417462776, 521273287] (.branch [1055110, 417456632, 520224256, 536794932] (.branch [6534, 344776630, 418505208] (.block w4_0) (.branch [1055110, 344774452, 417456632, 520224640] (.block w4_1) (.block w4_2))) (.branch [1120711, 276873216] (.block w4_3) (.branch [1120711, 344774452, 418505208, 521272832] (.block w4_4) (.block w4_5)))) (.branch [1120711, 518565038] (.branch [1120711, 417382704] (.block w4_6) (.branch [1120711, 417456632, 520150528, 534708159] (.block w4_7) (.block w4_8))) (.branch [344774452, 417456632, 521272832, 536784046] (.block w4_9) (.branch [417456632, 418453959, 485285814] (.block w4_10) (.block w4_11))))
  | 5 => .branch [1120711, 344774452, 417456632, 516468142, 520224704] (.branch [1120711, 171974664] (.branch [71680, 1120711, 417456632, 520148480] (.branch [2182, 1120711, 417456632, 520224256, 536739840, 536796983] (.branch [2182, 1118660] (.block w5_0) (.branch [2182, 1120711, 344774452, 418511352] (.block w5_1) (.block w5_2))) (.branch [6534, 335599104] (.branch [4356, 1120711, 335601286] (.block w5_3) (.block w5_4)) (.branch [55092, 1120711, 344776630] (.block w5_5) (.block w5_6)))) (.branch [1055110, 417456632, 520148480, 520224256, 536739840, 536794932] (.branch [1050758, 344774452, 417456632, 520224256, 536739840] (.branch [131071, 344776630] (.block w5_7) (.block w5_8)) (.branch [1055110, 344774452, 417456632, 503360512] (.block w5_9) (.block w5_10))) (.branch [1120711, 16646655, 344776630] (.branch [1120704, 344774452, 417456632, 516467886, 520224704] (.block w5_11) (.block w5_12)) (.branch [1120711, 113773742, 344774452, 417456632] (.block w5_13) (.block w5_14))))) (.branch [1120711, 343982384] (.branch [1120711, 276873648, 344776630, 418511359] (.branch [1120711, 192293002] (.block w5_15) (.branch [1120711, 276873520, 335599104, 534904824] (.block w5_16) (.block w5_17))) (.branch [1120711, 335599104, 417456632, 512556982] (.branch [1120711, 276879156, 417456632, 516489150] (.block w5_18) (.block w5_19)) (.branch [1120711, 335599364, 417456632, 516467886, 520224704] (.block w5_20) (.block w5_21)))) (.branch [1120711, 344774452, 402782208, 534904824] (.branch [1120711, 344723716, 417456632] (.branch [1120711, 344457220] (.block w5_22) (.block w5_23)) (.branch [1120711, 344774452, 344776630, 417458680] (.block w5_24) (.block w5_25))) (.branch [1120711, 344774452, 417456632, 503360646, 534904320] (.branch [1120711, 344774452, 417391032, 520224256] (.block w5_26) (.block w5_27)) (.branch [1120711, 344774452, 417456632, 516466862] (.block w5_28) (.block w5_29)))))) (.branch [1120711, 402776064, 417456632, 516751294] (.branch [1120711, 344774452, 516467886, 534904768, 536739840, 536869375] (.branch [1120711, 344774452, 417456632, 520224256, 535822336] (.branch [1120711, 344774452, 417456632, 516751294, 520224704] (.block w5_30) (.branch [1120711, 344774452, 417456632, 520158720, 536739840, 536805038] (.block w5_31) (.block w5_32))) (.branch [1120711, 344774452, 417460728] (.branch [1120711, 344774452, 417456632, 520224256, 536743936] (.block w5_33) (.block w5_34)) (.branch [1120711, 344774452, 418511352] (.block w5_35) (.block w5_36)))) (.branch [1120711, 344776630, 418505208] (.branch [1120711, 344776630, 417456632, 504479175] (.branch [1120711, 344776628, 417456632, 520224256] (.block w5_37) (.block w5_38)) (.branch [1120711, 344776630, 417456632, 520224256, 534904824] (.block w5_39) (.block w5_40))) (.branch [1120711, 348968894, 417456632, 520224256] (.branch [1120711, 345825206, 417456632, 503360512] (.block w5_41) (.block w5_42)) (.branch [1120711, 395106100] (.block w5_43) (.block w5_44))))) (.branch [1120711, 417456632, 520216064] (.branch [1120711, 417456632, 516423680] (.branch [1120711, 417384886] (.block w5_45) (.branch [1120711, 417456632, 485283636, 516425862] (.block w5_46) (.block w5_47))) (.branch [1120711, 417456632, 516484542, 520224256] (.branch [1120711, 417456632, 516467886, 520224256, 536739840, 536794928] (.block w5_48) (.block w5_49)) (.branch [1120711, 417456632, 516751294, 520224256, 533518132] (.block w5_50) (.block w5_51)))) (.branch [344774452, 403773895] (.branch [1120711, 418505208, 517516462] (.branch [1120711, 417456632, 520224256, 536739840, 536789296] (.block w5_52) (.block w5_53)) (.branch [269605319, 335599104] (.block w5_54) (.block w5_55))) (.branch [344774452, 418505208, 516467886, 521272832] (.branch [344774452, 417456632, 515943592, 520224256] (.block w5_56) (.block w5_57)) (.branch [417456632, 418453959, 518565038] (.block w5_58) (.block w5_59))))))
  | 6 => .branch [1120711, 344774448, 417456632] (.branch [1120711, 16646144, 344774452, 417456632, 520006830] (.branch [58936, 1120711, 344774452, 417456632, 516751294] (.branch [2182, 1120711, 344774452, 417456632, 520224256, 536739840, 536865278] (.branch [2182, 1120711, 192094281] (.branch [2048, 2182, 1120711, 344776500] (.block w6_0) (.branch [2182, 131071, 1120711, 417456632] (.block w6_1) (.block w6_2))) (.branch [2182, 1120711, 344774452, 345890807] (.block w6_3) (.branch [2182, 1120711, 344774452, 417456632, 517516462] (.block w6_4) (.block w6_5)))) (.branch [6144, 1120711] (.branch [2182, 1120711, 396287799] (.block w6_6) (.branch [4100] (.block w6_7) (.block w6_8))) (.branch [7687, 1120711, 344774452, 417456632, 516467886] (.block w6_9) (.branch [44206, 1120711, 344774452, 417456632, 520224256, 536739840, 536811975] (.block w6_10) (.block w6_11))))) (.branch [131071, 344774452, 403831239] (.branch [72135, 1179647] (.branch [65984, 1120711, 344774452, 418511359, 516751294] (.block w6_12) (.branch [71680, 1120711, 344774452, 417456632, 518565038] (.block w6_13) (.block w6_14))) (.branch [131071] (.block w6_15) (.branch [131071, 1120711, 344774452, 417456632, 516425862, 520224256, 536739840] (.block w6_16) (.block w6_17)))) (.branch [1114567] (.branch [1048576, 1120711, 417456632, 516467886] (.block w6_18) (.branch [1050758, 1120711, 345825206, 417456632, 520224256] (.block w6_19) (.block w6_20))) (.branch [1120711, 1397585, 344774452, 417456632, 520224256] (.block w6_21) (.branch [1120711, 9175088] (.block w6_22) (.block w6_23)))))) (.branch [1120711, 192096459, 417456632, 520224256] (.branch [1120711, 117571072, 344774452] (.branch [1120711, 20119617, 417456632, 516751294] (.branch [1120711, 16646655, 344774452, 417456632, 516467886, 520224256] (.block w6_24) (.branch [1120711, 16646655, 417456632, 536739840, 536794932] (.block w6_25) (.block w6_26))) (.branch [1120711, 20403025, 344774452, 417456632, 520224256, 536739840] (.block w6_27) (.branch [1120711, 33554431] (.block w6_28) (.block w6_29)))) (.branch [1120711, 121593687, 417456632] (.branch [1120711, 119414279, 344774452, 415293880] (.block w6_30) (.branch [1120711, 119414279, 345825079, 516467886] (.block w6_31) (.block w6_32))) (.branch [1120711, 171976842, 344774452, 417456632, 520224256, 536587503] (.block w6_33) (.branch [1120711, 192094408] (.block w6_34) (.block w6_35))))) (.branch [1120711, 335599104, 344774452, 417456632, 518565038] (.branch [1120711, 276873520, 417456632, 516423680] (.branch [1120711, 259997391, 344774452, 417456632, 516484542] (.block w6_36) (.branch [1120711, 276873520, 335599104, 417456632] (.block w6_37) (.block w6_38))) (.branch [1120711, 276873648, 417456632, 520224256] (.block w6_39) (.branch [1120711, 277922096] (.block w6_40) (.block w6_41)))) (.branch [1120711, 344491044, 344774452, 402776064] (.branch [1120711, 335599364, 344774452, 417456632, 520224256] (.block w6_42) (.branch [1120711, 343966752, 344774452] (.block w6_43) (.block w6_44))) (.branch [1120711, 344501422] (.block w6_45) (.branch [1120711, 344719360, 417456632, 520224256] (.block w6_46) (.block w6_47))))))) (.branch [1120711, 344774452, 417456632, 516751294, 517586415] (.branch [1120711, 344774452, 417456632, 512535552] (.branch [1120711, 344774452, 417333248, 417456632, 518848446] (.branch [1120711, 344774452, 402776064, 516467886, 518647294] (.branch [1120711, 344774452, 345825079] (.block w6_48) (.branch [1120711, 344774452, 395237172] (.block w6_49) (.block w6_50))) (.branch [1120711, 344774452, 415236224, 417456632, 520224256] (.block w6_51) (.branch [1120711, 344774452, 415279278, 417456632, 520224256, 536739840] (.block w6_52) (.block w6_53)))) (.branch [1120711, 344774452, 417456632, 469890560, 516467886, 534904824] (.branch [1120711, 344774452, 417439976] (.block w6_54) (.branch [1120711, 344774452, 417456632, 418505215] (.block w6_55) (.block w6_56))) (.branch [1120711, 344774452, 417456632, 485351928, 520224256] (.block w6_57) (.branch [1120711, 344774452, 417456632, 503360646, 516467886] (.block w6_58) (.block w6_59))))) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 534773760] (.branch [1120711, 344774452, 417456632, 516467886, 518645240] (.branch [1120711, 344774452, 417456632, 516425862, 520224256, 534904824] (.block w6_60) (.branch [1120711, 344774452, 417456632, 516467886, 516533487] (.block w6_61) (.block w6_62))) (.branch [1120711, 344774452, 417456632, 516467886, 520216576] (.block w6_63) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 529137188] (.block w6_64) (.block w6_65)))) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 536739840, 536870910] (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 536739840, 536739844] (.block w6_66) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 536739840, 536811968] (.block w6_67) (.block w6_68))) (.branch [1120711, 344774452, 417456632, 516467886, 521273280, 536739840, 536863224] (.block w6_69) (.branch [1120711, 344774452, 417456632, 516484798] (.block w6_70) (.block w6_71)))))) (.branch [1120711, 417448432] (.branch [1120711, 344774452, 417456632, 520224256, 536739840, 536870783] (.branch [1120711, 344774452, 417456632, 520224256, 521273287, 536739840, 536784046] (.branch [1120711, 344774452, 417456632, 516751294, 520224256, 536739840, 536799231] (.block w6_72) (.branch [1120711, 344774452, 417456632, 518565038, 520224256, 536739840, 536784046] (.block w6_73) (.block w6_74))) (.branch [1120711, 344774452, 417456632, 520224256, 534686894] (.block w6_75) (.branch [1120711, 344774452, 417456632, 520224256, 536739840, 536773668] (.block w6_76) (.block w6_77)))) (.branch [1120711, 344842036, 417456632, 516467886, 520224256, 536811520] (.branch [1120711, 344774452, 418505208, 516467886, 520224256, 536739840] (.block w6_78) (.branch [1120711, 344774452, 516467886, 520224256, 534904824, 536739840, 536869375] (.block w6_79) (.block w6_80))) (.branch [1120711, 345890807, 417456632, 516751294, 520224256, 533594046] (.block w6_81) (.branch [1120711, 402776064, 417456632, 520224256] (.block w6_82) (.block w6_83))))) (.branch [16646655, 344774452, 345840071] (.branch [1120711, 417456632, 516467886, 520224256, 529399604] (.branch [1120711, 417456632, 503360512, 516467886, 520224256, 536739840] (.block w6_84) (.branch [1120711, 417456632, 516467886, 517472256, 517789492, 520224256, 536739840] (.block w6_85) (.block w6_86))) (.branch [1120711, 417456632, 516467886, 520224256, 536739840, 536794932, 536870400] (.block w6_87) (.branch [1120711, 417456632, 520093696, 520224256, 536739840] (.block w6_88) (.block w6_89)))) (.branch [344774452, 417456632, 503316480] (.branch [269605319] (.block w6_90) (.branch [344774452, 402776064, 516467886] (.block w6_91) (.block w6_92))) (.branch [344774452, 417456632, 516467886, 521273287] (.block w6_93) (.branch [417456632, 516467886, 520224256, 521214407, 536739840] (.block w6_94) (.block w6_95)))))))
  | 7 => .branch [1120711, 335544320, 344774452] (.branch [1048576, 1120711, 344774452, 417456632, 516467886] (.branch [6534, 1120711, 344774452, 417456632, 516467886, 520224256] (.branch [2182, 1120711, 344774452, 417456632, 516467886, 520224256, 536739840, 536863224] (.block w7_0) (.block w7_1)) (.branch [71680, 1120711, 335599104] (.block w7_2) (.branch [131071, 1120711, 344719360] (.block w7_3) (.block w7_4)))) (.branch [1120711, 119414279, 192096459, 344774452, 516467886] (.branch [1120711, 16646655, 192096459, 417456632, 516467886, 536739840] (.block w7_5) (.branch [1120711, 20403025, 119414279, 344774452, 516467886] (.block w7_6) (.block w7_7))) (.branch [1120711, 171976842, 192096459, 417456632] (.block w7_8) (.branch [1120711, 268484608, 276873520, 417456632] (.block w7_9) (.block w7_10))))) (.branch [1120711, 344774452, 417456632, 512273444] (.branch [1120711, 344774452, 345890807, 417456632, 516467886, 520224256, 536739840, 536862711] (.branch [1120711, 344493222] (.block w7_11) (.block w7_12)) (.branch [1120711, 344774452, 415277224, 417456632, 517586415] (.block w7_13) (.branch [1120711, 344774452, 417456632, 418511359, 516467886, 520224256, 535750200] (.block w7_14) (.block w7_15)))) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 536739840, 536811975, 536862711] (.branch [1120711, 344774452, 417456632, 516467886, 517586415, 520224256, 536739840, 536853999] (.block w7_16) (.branch [1120711, 344774452, 417456632, 516467886, 520224256, 529399604, 536739840, 536863224] (.block w7_17) (.block w7_18))) (.branch [1120711, 344774452, 417456632, 520224256, 533331630, 536739840] (.block w7_19) (.branch [119414279, 344774452, 516467886] (.block w7_20) (.block w7_21)))))
  | 8 => .block w8_0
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
private lemma c2_0 : w2_0.all (blocked 2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c3_0 : w3_0.all (blocked 3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c3_1 : w3_1.all (blocked 3) = true := by decide +kernel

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
private lemma c4_4 : w4_4.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_5 : w4_5.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_6 : w4_6.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_7 : w4_7.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_8 : w4_8.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_9 : w4_9.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_10 : w4_10.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_11 : w4_11.all (blocked 4) = true := by decide +kernel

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
private lemma c5_17 : w5_17.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_18 : w5_18.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_19 : w5_19.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_20 : w5_20.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_21 : w5_21.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_22 : w5_22.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_23 : w5_23.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_24 : w5_24.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_25 : w5_25.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_26 : w5_26.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_27 : w5_27.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_28 : w5_28.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_29 : w5_29.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_30 : w5_30.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_31 : w5_31.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_32 : w5_32.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_33 : w5_33.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_34 : w5_34.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_35 : w5_35.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_36 : w5_36.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_37 : w5_37.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_38 : w5_38.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_39 : w5_39.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_40 : w5_40.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_41 : w5_41.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_42 : w5_42.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_43 : w5_43.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_44 : w5_44.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_45 : w5_45.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_46 : w5_46.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_47 : w5_47.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_48 : w5_48.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_49 : w5_49.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_50 : w5_50.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_51 : w5_51.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_52 : w5_52.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_53 : w5_53.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_54 : w5_54.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_55 : w5_55.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_56 : w5_56.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_57 : w5_57.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_58 : w5_58.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c5_59 : w5_59.all (blocked 5) = true := by decide +kernel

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
private lemma c6_28 : w6_28.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_29 : w6_29.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_30 : w6_30.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_31 : w6_31.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_32 : w6_32.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_33 : w6_33.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_34 : w6_34.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_35 : w6_35.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_36 : w6_36.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_37 : w6_37.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_38 : w6_38.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_39 : w6_39.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_40 : w6_40.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_41 : w6_41.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_42 : w6_42.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_43 : w6_43.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_44 : w6_44.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_45 : w6_45.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_46 : w6_46.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_47 : w6_47.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_48 : w6_48.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_49 : w6_49.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_50 : w6_50.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_51 : w6_51.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_52 : w6_52.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_53 : w6_53.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_54 : w6_54.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_55 : w6_55.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_56 : w6_56.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_57 : w6_57.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_58 : w6_58.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_59 : w6_59.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_60 : w6_60.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_61 : w6_61.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_62 : w6_62.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_63 : w6_63.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_64 : w6_64.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_65 : w6_65.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_66 : w6_66.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_67 : w6_67.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_68 : w6_68.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_69 : w6_69.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_70 : w6_70.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_71 : w6_71.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_72 : w6_72.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_73 : w6_73.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_74 : w6_74.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_75 : w6_75.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_76 : w6_76.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_77 : w6_77.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_78 : w6_78.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_79 : w6_79.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_80 : w6_80.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_81 : w6_81.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_82 : w6_82.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_83 : w6_83.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_84 : w6_84.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_85 : w6_85.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_86 : w6_86.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_87 : w6_87.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_88 : w6_88.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_89 : w6_89.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_90 : w6_90.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_91 : w6_91.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_92 : w6_92.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_93 : w6_93.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_94 : w6_94.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c6_95 : w6_95.all (blocked 6) = true := by decide +kernel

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
private lemma c8_0 : w8_0.all (blocked 8) = true := by decide +kernel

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
  · simp only [states, stateIndex, StateIndex.entries, c2_0]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c3_0, c3_1]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10, c4_11]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11, c5_12, c5_13, c5_14, c5_15, c5_16, c5_17, c5_18, c5_19, c5_20, c5_21, c5_22, c5_23, c5_24, c5_25, c5_26, c5_27, c5_28, c5_29, c5_30, c5_31, c5_32, c5_33, c5_34, c5_35, c5_36, c5_37, c5_38, c5_39, c5_40, c5_41, c5_42, c5_43, c5_44, c5_45, c5_46, c5_47, c5_48, c5_49, c5_50, c5_51, c5_52, c5_53, c5_54, c5_55, c5_56, c5_57, c5_58, c5_59]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11, c6_12, c6_13, c6_14, c6_15, c6_16, c6_17, c6_18, c6_19, c6_20, c6_21, c6_22, c6_23, c6_24, c6_25, c6_26, c6_27, c6_28, c6_29, c6_30, c6_31, c6_32, c6_33, c6_34, c6_35, c6_36, c6_37, c6_38, c6_39, c6_40, c6_41, c6_42, c6_43, c6_44, c6_45, c6_46, c6_47, c6_48, c6_49, c6_50, c6_51, c6_52, c6_53, c6_54, c6_55, c6_56, c6_57, c6_58, c6_59, c6_60, c6_61, c6_62, c6_63, c6_64, c6_65, c6_66, c6_67, c6_68, c6_69, c6_70, c6_71, c6_72, c6_73, c6_74, c6_75, c6_76, c6_77, c6_78, c6_79, c6_80, c6_81, c6_82, c6_83, c6_84, c6_85, c6_86, c6_87, c6_88, c6_89, c6_90, c6_91, c6_92, c6_93, c6_94, c6_95]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, c7_8, c7_9, c7_10, c7_11, c7_12, c7_13, c7_14, c7_15, c7_16, c7_17, c7_18, c7_19, c7_20, c7_21]
  · simp only [states, stateIndex, StateIndex.entries, c8_0]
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

private lemma subsetCount : inputSubsets.length = 64 := by decide +kernel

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
    have hv := checkedRoots i (Nat.zero_le i) (by have := subsetCount ▸ hi; omega)
    have hv' := List.all_eq_true.1 hv s (List.mem_range.2 (by omega))
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h] using hv'
  have hcov := coversP_ok (by decide +kernel : truthMask &&& truthMask = truthMask) pairs validPairs hrun
  have hlen := run_len hrun
  have hblocked : listed s ws = true := by
    simpa [rootCheck, hcov, Nat.not_lt.mpr hlen] using hc
  exact impossibleState s hs _ (listed_mem hblocked) (Run.perm (sortState_perm ws) hrun)

private def rowInput (r : Fin 29) : Fin 6 → Bool :=
  fun i => ([4, 5, 7, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 25, 26, 27, 28, 32, 34, 35, 36, 40, 41, 43, 48, 49, 51, 57, 59][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 29,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 29, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 29,
    (18446744008964235264 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744008964235264 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 29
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
      have h21 : truthMask < 2 ^ 29 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744008964235264 : Nat).testBit (tableIndex x)) : False := by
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



def fullTarget (x : Fin 7 → Bool) : Bool :=
  (340282366920938057358083425415137853440 : Nat).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma upper : HasCircuitSize 7 fullTarget 11 := by
  exact ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
/- Gate restriction adapted from PEqualNP upstream at commit
   53f7d54da7c9f895fcaf64df27fb1c8a6a8994c5, MetaComplexity/Helpers/{Shannon,Support,Elim}.
   This selection keeps only dependencies used by the single-input simplification pass.
   Names are local to coexist with the frontier checker. -/

def gateFixWiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma gateFixWiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    gateFixWiresFrom (gs ++ gs') w = gateFixWiresFrom gs' (gateFixWiresFrom gs w) := by
  simp [gateFixWiresFrom, List.foldl_append]

lemma gateFixWiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gateFixWiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [gateFixWiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : gateFixWiresFrom (g :: gs) w
        = gateFixWiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

lemma gateFixLength_wiresFrom (gs : List Gate) (w : List Bool) :
    (gateFixWiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := gateFixWiresFrom_prefix gs w
  rw [ht]; simp [hl]

def GateFixOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

variable {n : ℕ}

lemma gateFixGetD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma gateFixGetD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateFixGateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

lemma gateFixMem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

lemma gateFixMem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateFixGateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  gateFixMem_foldr_union _ _ _

def gateFixSuppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateFixGateSupp L g]) L

def gateFixInputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def GateFixAgree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

lemma gateFixAgree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), GateFixAgree x y L w w' →
      GateFixAgree x y (gateFixSuppsFrom gs L) (gateFixWiresFrom gs w) (gateFixWiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateFixGateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [gateFixGetD_snoc_eq] at hj
      rw [h1, gateFixGetD_snoc_eq, h2, gateFixGetD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((gateFixMem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [gateFixGetD_snoc_ne _ _ _ _ hjl] at hj
      rw [gateFixGetD_snoc_ne _ _ _ _ (by omega), gateFixGetD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

lemma gateFixAgree_inputs (x y : Fin n → Bool) :
    GateFixAgree x y (gateFixInputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [gateFixInputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [gateFixInputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def gateFixNormGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

lemma gateFixNormGate_eval (g : Gate) (F : ℕ → Bool) :
    (gateFixNormGate g).op.eval ((gateFixNormGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [gateFixNormGate]
  cases inputs <;> simp [GateOp.eval]

def GateFixNOk (g : Gate) : Prop := GateFixOk g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

lemma gateFixNormGate_nok (g : Gate) (h : GateFixOk g) : GateFixNOk (gateFixNormGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [gateFixNormGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [gateFixNormGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [gateFixNormGate] <;> omega

lemma gateFixWiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    gateFixWiresFrom (gs.map gateFixNormGate) w = gateFixWiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : gateFixWiresFrom ((g :: gs).map gateFixNormGate) w = gateFixWiresFrom (gs.map gateFixNormGate)
        (w ++ [(gateFixNormGate g).op.eval ((gateFixNormGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : gateFixWiresFrom (g :: gs) w
        = gateFixWiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, gateFixNormGate_eval, ih]

inductive GateFixStat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def GateFixStat.val (w : List Bool) : GateFixStat → Bool
  | GateFixStat.const c => c
  | GateFixStat.wire j => w.getD j false

def GateFixStat.Valid (m : ℕ) : GateFixStat → Prop
  | GateFixStat.const _ => True
  | GateFixStat.wire j => j < m

def gateFixSimpNot (m : ℕ) : List GateFixStat → Option Gate × GateFixStat
  | [] => (none, GateFixStat.const true)
  | GateFixStat.const c :: _ => (none, GateFixStat.const (!c))
  | GateFixStat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, GateFixStat.wire m)

def gateFixSimpAnd (m : ℕ) : List GateFixStat → Option Gate × GateFixStat
  | [] => (none, GateFixStat.const true)
  | [GateFixStat.const c] => (none, GateFixStat.const c)
  | [GateFixStat.wire j] => (none, GateFixStat.wire j)
  | [GateFixStat.const c, GateFixStat.const d] => (none, GateFixStat.const (c && d))
  | [GateFixStat.const c, GateFixStat.wire j] => (none, bif c then GateFixStat.wire j else GateFixStat.const false)
  | [GateFixStat.wire j, GateFixStat.const c] => (none, bif c then GateFixStat.wire j else GateFixStat.const false)
  | [GateFixStat.wire j, GateFixStat.wire k] => (some ⟨GateOp.and, [j, k]⟩, GateFixStat.wire m)
  | _ => (none, GateFixStat.const false)

def gateFixSimpOr (m : ℕ) : List GateFixStat → Option Gate × GateFixStat
  | [] => (none, GateFixStat.const false)
  | [GateFixStat.const c] => (none, GateFixStat.const c)
  | [GateFixStat.wire j] => (none, GateFixStat.wire j)
  | [GateFixStat.const c, GateFixStat.const d] => (none, GateFixStat.const (c || d))
  | [GateFixStat.const c, GateFixStat.wire j] => (none, bif c then GateFixStat.const true else GateFixStat.wire j)
  | [GateFixStat.wire j, GateFixStat.const c] => (none, bif c then GateFixStat.const true else GateFixStat.wire j)
  | [GateFixStat.wire j, GateFixStat.wire k] => (some ⟨GateOp.or, [j, k]⟩, GateFixStat.wire m)
  | _ => (none, GateFixStat.const false)

def gateFixSimplify (op : GateOp) (m : ℕ) (ins : List GateFixStat) : Option Gate × GateFixStat :=
  match op with
  | GateOp.and => gateFixSimpAnd m ins
  | GateOp.or => gateFixSimpOr m ins
  | GateOp.not => gateFixSimpNot m ins
  | _ => (none, GateFixStat.const false)

lemma gateFixSimplify_ok (op : GateOp) (m : ℕ) (ins : List GateFixStat) :
    ∀ g ∈ (gateFixSimplify op m ins).1, GateFixOk g := by
  intro g hg
  cases op <;> simp only [gateFixSimplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [gateFixSimpAnd] at hg <;> (subst hg; simp [GateFixOk])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [gateFixSimpOr] at hg <;> (subst hg; simp [GateFixOk])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [gateFixSimpNot] at hg <;> (subst hg; simp [GateFixOk])
  · simp at hg
  · simp at hg

lemma gateFixSimplify_count (op : GateOp) (m : ℕ) (ins : List GateFixStat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, GateFixStat.const c ∈ ins) :
    (gateFixSimplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [gateFixSimplify, gateFixSimpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [gateFixSimplify, gateFixSimpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [gateFixSimplify, gateFixSimpNot]

lemma gateFixSimplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List GateFixStat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((gateFixSimplify op w.length ins).2).Valid (w.length + (gateFixSimplify op w.length ins).1.toList.length) ∧
    ((gateFixSimplify op w.length ins).2).val (gateFixWiresFrom (gateFixSimplify op w.length ins).1.toList w)
      = op.eval (ins.map (GateFixStat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [gateFixSimplify, gateFixSimpAnd, GateFixStat.Valid, GateFixStat.val, GateOp.eval]
    · cases a <;> simp_all [gateFixSimplify, gateFixSimpAnd, GateFixStat.Valid, GateFixStat.val, GateOp.eval, gateFixWiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [gateFixSimplify, gateFixSimpAnd, GateFixStat.Valid, GateFixStat.val, GateOp.eval, gateFixWiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [gateFixSimplify, gateFixSimpOr, GateFixStat.Valid, GateFixStat.val, GateOp.eval]
    · cases a <;> simp_all [gateFixSimplify, gateFixSimpOr, GateFixStat.Valid, GateFixStat.val, GateOp.eval, gateFixWiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [gateFixSimplify, gateFixSimpOr, GateFixStat.Valid, GateFixStat.val, GateOp.eval, gateFixWiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [gateFixSimplify, gateFixSimpNot, GateFixStat.Valid, GateFixStat.val, GateOp.eval]
    · cases a <;> simp_all [gateFixSimplify, gateFixSimpNot, GateFixStat.Valid, GateFixStat.val, GateOp.eval, gateFixWiresFrom]

def gateFixElimStep (n : ℕ) (acc : List GateFixStat × List Gate) (g : Gate) : List GateFixStat × List Gate :=
  (acc.1 ++ [(gateFixSimplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).2],
    acc.2 ++ (gateFixSimplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).1.toList)

def gateFixElim (n : ℕ) (gs : List Gate) (acc : List GateFixStat × List Gate) : List GateFixStat × List Gate :=
  gs.foldl (gateFixElimStep n) acc

lemma gateFixGetD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

lemma gateFixElim_getD (n k : ℕ) (d : GateFixStat) (gs : List Gate) : ∀ acc : List GateFixStat × List Gate,
    k < acc.1.length → (gateFixElim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : gateFixElim n (g :: gs) acc = gateFixElim n gs (gateFixElimStep n acc g) := rfl
    rw [h3, ih (gateFixElimStep n acc g) (by simp [gateFixElimStep]; omega)]
    exact gateFixGetD_snoc_ne _ _ _ _ (by omega)

lemma gateFixToList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

lemma gateFixElim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List GateFixStat × List Gate,
    (∀ g ∈ acc.2, GateFixOk g) → ∀ g ∈ (gateFixElim n gs acc).2, GateFixOk g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (gateFixElimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact gateFixSimplify_ok _ _ _ g' (by simpa using h1)

lemma gateFixElim_len (n : ℕ) (gs : List Gate) : ∀ acc : List GateFixStat × List Gate,
    (gateFixElim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [gateFixElim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (gateFixElimStep n acc g)
    have h2 : (gateFixElimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [gateFixElimStep, List.length_append]
      have := gateFixToList_length_le (gateFixSimplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).1
      omega
    have h3 : gateFixElim n (g :: gs) acc = gateFixElim n gs (gateFixElimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

lemma gateFixElim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List GateFixStat × List Gate,
    (∀ g ∈ gs, GateFixNOk g) → k < acc.1.length → (∃ c, acc.1.getD k (GateFixStat.const false) = GateFixStat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (gateFixElim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : gateFixElim n (g :: gs) acc = gateFixElim n gs (gateFixElimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (gateFixSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).1 = none := by
        apply gateFixSimplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (gateFixElimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (gateFixSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := gateFixElim_len n gs (gateFixElimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (gateFixElimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [gateFixElimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [gateFixElimStep]
          rw [gateFixGetD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (gateFixElimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [gateFixElimStep, List.length_append]
        have := gateFixToList_length_le (gateFixSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (GateFixStat.const false))).1
        omega
      omega

lemma GateFixStat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : GateFixStat, s.Valid m → s.Valid m'
  | GateFixStat.const _, _ => trivial
  | GateFixStat.wire _, hj => lt_of_lt_of_le hj h

lemma GateFixStat.val_append (w t : List Bool) : ∀ s : GateFixStat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | GateFixStat.const _, _ => rfl
  | GateFixStat.wire _, hj => List.getD_append _ _ _ _ hj

def GateFixInv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List GateFixStat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (GateFixStat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (GateFixStat.const false)).val (gateFixWiresFrom acc.2 y) = w.getD i false

lemma gateFixInv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List GateFixStat × List Gate), (∀ g ∈ gs, GateFixOk g) → GateFixInv n y w acc →
      GateFixInv n y (gateFixWiresFrom gs w) (gateFixElim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (gateFixElimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := gateFixWiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', gateFixLength_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (GateFixStat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := gateFixSimplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := gateFixSimplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (GateFixStat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : gateFixWiresFrom (acc.2 ++ r.1.toList) y = gateFixWiresFrom r.1.toList w' := by
      rw [gateFixWiresFrom_append]
    obtain ⟨t, ht, htl⟩ := gateFixWiresFrom_prefix r.1.toList w'
    refine ⟨by simp [gateFixElimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (GateFixStat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (GateFixStat.const false)).val (gateFixWiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [gateFixGetD_snoc_eq, hl, gateFixGetD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [gateFixGetD_snoc_ne _ _ _ _ hil, gateFixGetD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨GateFixStat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, GateFixStat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def gateFixInitStats (n : ℕ) (b : Bool) : List GateFixStat :=
  List.ofFn (fun i : Fin n => GateFixStat.wire i) ++ [GateFixStat.const b]

lemma gateFixInv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    GateFixInv n (List.ofFn y) (List.ofFn y ++ [b]) (gateFixInitStats n b, []) := by
  refine ⟨by simp [gateFixInitStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => GateFixStat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [gateFixInitStats]
    rw [gateFixGetD_snoc_len _ _ _ _ l1, gateFixGetD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [gateFixInitStats]
    rw [gateFixGetD_snoc_ne _ _ _ _ (by omega), gateFixGetD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, GateFixStat.Valid, GateFixStat.val, gateFixWiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

lemma gateFixOfFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

lemma gateFixSupp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (gateFixSuppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateFixGateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [gateFixGetD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (gateFixMem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [gateFixGetD_snoc_ne _ _ _ _ hjl]; exact h j hj

lemma gateFixInputSupps_getD (m j : ℕ) (h : j < m) :
    (gateFixInputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [gateFixInputSupps, h]

lemma gateFixInputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (gateFixInputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (gateFixInputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := gateFixInputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [gateFixInputSupps]; omega)]; simp

lemma gateFixGate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map gateFixNormGate with hgs
  have hnok : ∀ g ∈ gs, GateFixNOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact gateFixNormGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (gateFixWiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, gateFixWiresFrom_norm, ← hev x]; rfl
  set acc := gateFixElim n gs (gateFixInitStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      GateFixInv n (List.ofFn y) (gateFixWiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [gateFixOfFn_snoc]
    exact gateFixInv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (gateFixInv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (GateFixStat.const false)).val (gateFixWiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (GateFixStat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (GateFixStat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := gateFixElim_len_lt n n gs (gateFixInitStats n b, []) hnok (by simp [gateFixInitStats])
          ⟨b, gateFixGetD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, gateFixElim_getD n n _ gs _ (by simp [gateFixInitStats])] at hst
          have hb : (gateFixInitStats n b).getD n (GateFixStat.const false) = GateFixStat.const b :=
            gateFixGetD_snoc_len _ _ _ _ (by simp)
          rw [show ((gateFixInitStats n b, ([] : List Gate))).1 = gateFixInitStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := gateFixSupp_noread n gs (gateFixInputSupps (n + 1)) hread (gateFixInputSupps_noread n) C.output hout
        have hag := (gateFixAgree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (gateFixAgree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, gateFixElim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def rstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (rstep W g) (rstep W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [rstep]; omega, by simp [rstep]; omega, ?_⟩
  intro w
  simp only [rstep, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, gateFixGetD_snoc_eq, gateFixGetD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl rstep W) ((gs.map (relGate n m π)).foldl rstep W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output



def sink : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def shifted (x : Fin 7 → Bool) : Bool := fullTarget (x ∘ sink)

def cofactor (x : Fin 6 → Bool) : Bool :=
  (18446744008964235264 : Nat).testBit (tableIndex x)

lemma dependsLast : ∃ x : Fin 7 → Bool,
    shifted (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ shifted x := by
  exact ⟨fun i => (14 : Nat).testBit i.val, by decide +kernel⟩

lemma restrictedNonconstant : ∃ y y' : Fin 6 → Bool,
    shifted (Fin.snoc y true) ≠ shifted (Fin.snoc y' true) := by
  exact ⟨fun i => (0 : Nat).testBit i.val,
    fun i => (13 : Nat).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma restrictEval : ∀ x : Fin 6 → Bool,
    shifted (Fin.snoc x true) = cofactor x := by decide +kernel

lemma lower (s : Nat) (h : HasCircuitSize 7 fullTarget s) : 11 ≤ s := by
  by_contra hlt
  obtain ⟨C, hfan, hsize, hrep⟩ := h
  have hbound : HasCircuitSize 7 fullTarget (9 + 1) :=
    ⟨C, hfan, Nat.le_trans hsize (by omega), hrep⟩
  have hshift : HasCircuitSize 7 shifted (9 + 1) := relabel_size sink fullTarget _ hbound
  obtain ⟨D, hD, hsizeD, hevalD⟩ :=
    gateFixGate_elim 6 shifted true 9 dependsLast restrictedNonconstant hshift
  exact rulesOut D hD hsizeD (fun y => (hevalD y).trans (restrictEval y))

end PEqualNP.Outside.V_meta_111967__k11_aux

theorem PEqualNP.Outside.V_meta_111967__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938057358083425415137853440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938057358083425415137853440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_111967__k11_aux.upper, PEqualNP.Outside.V_meta_111967__k11_aux.lower⟩
