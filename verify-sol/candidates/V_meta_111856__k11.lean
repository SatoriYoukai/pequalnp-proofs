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

namespace PEqualNP.Outside.V_meta_111856__k11_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 30 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 30) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 30)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 30)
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

def roots : List Nat := [307648169, 77292577, 417564466, 520353852, 537132992, 1073479680]
def target : Nat := 1016320000
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (19, 29), (10, 29), (19, 26), (11, 12), (22, 20), (25, 28), (5, 17),
  (19, 20), (7, 12), (13, 16), (4, 27), (24, 26), (13, 26), (10, 15),
  (19, 23), (0, 20), (22, 29), (22, 28), (4, 15), (25, 12), (21, 23),
  (13, 12), (6, 29), (5, 23), (25, 20), (25, 27), (3, 12), (5, 28),
  (13, 15), (10, 14), (24, 29), (18, 20), (5, 16), (11, 29), (5, 14),
  (8, 15), (25, 26), (22, 27), (13, 14), (10, 17), (10, 20), (11, 15),
  (7, 29), (18, 29), (5, 12), (5, 26), (8, 29), (10, 23), (10, 12),
  (22, 23), (21, 29), (1, 23), (11, 27), (25, 29), (5, 27), (2, 26),
  (21, 27), (24, 27), (10, 16), (3, 28), (8, 27), (13, 29), (25, 14),
  (0, 14), (1, 27), (2, 12), (2, 15), (3, 14), (4, 28), (6, 12),
  (6, 15), (7, 14), (11, 14), (11, 16), (13, 17), (5, 15), (7, 20),
  (1, 29), (2, 29), (21, 26), (9, 29)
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
  if i < 1152 then
    if i < 576 then
      if i < 288 then
        if i < 144 then
          if i < 64 then
            if i < 32 then
              if i < 16 then
                ([1073479680, 520353852, 537132992, 417564466, 77292577, 307648169, 452450235, 614203361, 77070336, 520353792, 260096, 1073741760, 402882608, 262143, 954466290, 553387971] : List Nat).getD (i - 0) 0
              else
                ([656177357, 417333248, 614203328, 486270771, 766093654, 996449246, 536608831, 613941248, 479978545, 418633651, 1201825, 537131008, 417564416, 520093696, 1073739836, 417585074] : List Nat).getD (i - 16) 0
            else
              if i < 48 then
                ([153216, 1073632937, 1057226748, 1073710898, 302141480, 525860541, 536870912, 844627945, 1057224764, 307648128, 1197089, 418629427, 530316349, 417562672, 77292544, 307494912] : List Nat).getD (i - 32) 0
              else
                ([441964217, 411272240, 231168, 954435378, 77331489, 307646504, 535035710, 77291552, 307746729, 77297313, 77332479, 8586272, 67330080, 452351657, 1073701921, 34885769] : List Nat).getD (i - 48) 0
          else
            if i < 96 then
              if i < 80 then
                ([77070369, 844519081, 77268000, 316102313, 525751977, 614163489, 383743657, 77218849, 272762400, 303191081, 222208, 77326113, 954466240, 436457528, 251776, 1073739776] : List Nat).getD (i - 64) 0
              else
                ([9688993, 470022192, 1022885888, 486246194, 1023148019, 537122688, 67368992, 9651233, 530315324, 76768289, 520343608, 536346559, 954204160, 1057226688, 538181568, 939786176] : List Nat).getD (i - 80) 0
            else
              if i < 112 then
                ([1073710848, 521402428, 8619808, 418633650, 450352825, 844627904, 1073731515, 1016594432, 452450176, 452450217, 553648067, 621291588, 1073632896, 417564448, 1066926080, 535033916] : List Nat).getD (i - 96) 0
              else
                if i < 128 then
                  ([996409344, 1056964608, 63, 262080, 1048576, 528742460, 1016856561, 1201792, 316135337, 411273008, 989321147, 1067188221, 402653184, 418613042, 1073631272, 383669929] : List Nat).getD (i - 112) 0
                else
                  ([402913328, 996671454, 1073709056, 545521600, 989331451, 520353824, 939786224, 996671487, 1038856054, 1073631232, 77292576, 452198400, 459538462, 470016048, 479945761, 1073741793] : List Nat).getD (i - 128) 0
        else
          if i < 208 then
            if i < 176 then
              if i < 160 then
                ([484673330, 520093756, 8388608, 417595186, 452449977, 479952944, 229376, 77284385, 316036777, 417584946, 417595391, 604241856, 614202401, 151552, 77330432, 411271216] : List Nat).getD (i - 144) 0
              else
                ([445895737, 1073481727, 77330337, 307648161, 379286569, 402884400, 417333298, 417465888, 537024128, 1073479743, 1073677344, 261120, 273831585, 374757033, 417562624, 503574584] : List Nat).getD (i - 160) 0
            else
              if i < 192 then
                ([536336315, 956270579, 1073701888, 67108864, 307746473, 407078448, 417564464, 418633523, 484697906, 486014976, 520245288, 525858876, 537132032, 1073612320, 1073709104, 1073741820] : List Nat).getD (i - 176) 0
              else
                ([261760, 261888, 303191721, 418633659, 538181601, 77296673, 307646464, 307648168, 349922849, 479723520, 479984689, 537132800, 954455986, 1073700896, 1073741810, 77223552] : List Nat).getD (i - 192) 0
          else
            if i < 240 then
              if i < 224 then
                ([307648160, 408978194, 417530912, 417563696, 417564208, 417564479, 452448312, 452450226, 486237217, 520091579, 520353840, 537132672, 553388031, 1201185, 1201833, 77325345] : List Nat).getD (i - 208) 0
              else
                ([303190056, 417589042, 520353832, 521403453, 535004978, 537102080, 1073740861, 1073741801, 153257, 307648191, 417585083, 451139386, 520323120, 520353855, 536901824, 537133055] : List Nat).getD (i - 224) 0
            else
              if i < 256 then
                ([614201376, 656146432, 920649705, 1073741630, 68379681, 77291520, 77292607, 307647529, 307648040, 307713705, 307756713, 415467056, 417564659, 417580850, 452187963, 452429618] : List Nat).getD (i - 240) 0
              else
                if i < 272 then
                  ([452450106, 479979313, 536762047, 537132995, 997646335, 1062731773, 1073741501, 1987, 196640, 144802066, 272783008, 307627552, 307757055, 402903088, 460740287, 520355839] : List Nat).getD (i - 256) 0
                else
                  ([536868927, 536910784, 614094497, 844617641, 855529451, 1071906814, 132608, 148480, 197632, 221184, 231218, 5506689, 268566560, 306337320, 307494953, 307648491] : List Nat).getD (i - 272) 0
      else
        if i < 432 then
          if i < 352 then
            if i < 320 then
              if i < 304 then
                ([307746747, 417562674, 418875315, 525598720, 528743484, 536872896, 614203360, 614203391, 656408525, 664763629, 670859215, 844365824, 954435570, 996671424, 1073510605, 260156] : List Nat).getD (i - 288) 0
              else
                ([68706305, 77293089, 77293539, 117471244, 273827361, 302143144, 345728033, 417431826, 418895795, 441865897, 520355516, 520355644, 530055168, 536608575, 536608768, 536839999] : List Nat).getD (i - 304) 0
            else
              if i < 336 then
                ([536979776, 537131200, 545521632, 656408575, 954697714, 997611177, 1005035518, 1059059965, 1073481667, 5658241, 9962497, 77332449, 307385897, 307646505, 374830761, 525850297] : List Nat).getD (i - 320) 0
              else
                ([534773437, 537131328, 543425474, 553648127, 614172448, 844519401, 989222569, 1063779326, 1068235134, 1073510655, 1073588566, 1073588607, 30925, 132128, 147488, 1270817] : List Nat).getD (i - 336) 0
          else
            if i < 384 then
              if i < 368 then
                ([14681858, 76095488, 77297321, 272629760, 306451080, 307643425, 307721897, 318134187, 413368626, 417431858, 441964473, 452351675, 520314912, 520354876, 525751997, 536870911] : List Nat).getD (i - 352) 0
              else
                ([537093120, 553385984, 604241888, 614168225, 614169825, 846616555, 1062622889, 1073735475, 9688960, 39081609, 75719712, 77071393, 77094913, 77095937, 77218816, 77266976] : List Nat).getD (i - 368) 0
            else
              if i < 400 then
                ([77267968, 77291553, 77301504, 77331517, 77332129, 77332257, 218212372, 272860960, 301989888, 303452329, 307515529, 307515561, 369324072, 418895803, 453023772, 470020144] : List Nat).getD (i - 384) 0
              else
                if i < 416 then
                  ([486274995, 530277409, 534773760, 536237737, 537131968, 587471052, 614164449, 620718051, 765984768, 766246870, 767290743, 800979423, 1023117106, 1073519582, 1073628193, 1073706665] : List Nat).getD (i - 400) 0
                else
                  ([1073731456, 108886, 222241, 255744, 5658281, 8610848, 35017897, 35018377, 77094945, 77144064, 77144097, 77217824, 77298925, 77326131, 119275533, 281216544] : List Nat).getD (i - 416) 0
        else
          if i < 496 then
            if i < 464 then
              if i < 448 then
                ([302250024, 402882560, 417432338, 443996091, 450353081, 452417193, 479978529, 536831039, 614197025, 771600343, 928939757, 956039168, 1065155551, 1072539998, 1072544734, 1073519615] : List Nat).getD (i - 432) 0
              else
                ([39902, 226944, 9437184, 35018409, 77071361, 77160449, 77202464, 77268001, 307516041, 412342193, 529791036, 546570176, 614198625, 689998166, 766246911, 809762784] : List Nat).getD (i - 448) 0
            else
              if i < 480 then
                ([839122920, 1023148018, 132640, 151584, 16515075, 67331104, 67368960, 76760097, 77145089, 77327735, 229113878, 383516672, 383738913, 418381824, 459538495, 486270770] : List Nat).getD (i - 464) 0
              else
                ([521404093, 524549692, 536344636, 538706113, 547881282, 621543364, 656177407, 766093695, 955514867, 989069312, 989331392, 996449279, 1006411743, 1023141683, 1073632929, 9688097] : List Nat).getD (i - 480) 0
          else
            if i < 528 then
              if i < 512 then
                ([9689019, 76808097, 269637281, 412341297, 418629426, 418633522, 445896633, 470022176, 470022204, 484704050, 485746483, 486262579, 486276915, 486277119, 513537081, 521664701] : List Nat).getD (i - 496) 0
              else
                ([529792061, 546570209, 593763278, 613001536, 614201344, 1023148001, 2047, 249856, 251520, 259968, 262016, 1201824, 8619776, 67330048, 77322112, 302141440] : List Nat).getD (i - 512) 0
            else
              if i < 544 then
                ([402913280, 406980128, 408944658, 409175858, 411041792, 412337201, 417585024, 417593344, 441964201, 445894712, 452198459, 459538432, 459800575, 469991472, 479953968, 479982641] : List Nat).getD (i - 528) 0
              else
                if i < 560 then
                  ([486246195, 486270001, 486270753, 503566392, 503576632, 517994169, 519559099, 520083387, 520343552, 520343600, 536084415, 542638017, 551813058, 571998153, 613679073, 614201249] : List Nat).getD (i - 544) 0
                else
                  ([655108172, 656177344, 656408512, 766093632, 939524096, 946077650, 948174784, 948174832, 954466098, 954466288, 996410334, 996449216, 996670430, 997457920, 1006895088, 1016856545] : List Nat).getD (i - 560) 0
    else
      if i < 864 then
        if i < 720 then
          if i < 640 then
            if i < 608 then
              if i < 592 then
                ([1023147968, 1038614528, 1056702464, 1056964603, 1057224704, 1058799616, 1067186236, 1073490047, 1073710880, 1073739808, 1073740800, 1073741440, 1073741568, 254976, 1196064, 1197056] : List Nat).getD (i - 576) 0
              else
                ([1200128, 1200160, 1262625, 8585248, 8586240, 9655969, 9659425, 16242563, 16517059, 33574920, 68157440, 75759392, 76546048, 76767264, 77070399, 77223585] : List Nat).getD (i - 592) 0
            else
              if i < 624 then
                ([77332416, 119275583, 119306445, 229222742, 268567584, 269632545, 272760864, 272762368, 273831584, 303191080, 303191720, 349832736, 379211816, 383776681, 402898992, 412341937] : List Nat).getD (i - 608) 0
              else
                ([418633600, 459578334, 484173361, 485721906, 519567291, 521402429, 525860521, 530316321, 530316348, 535035698, 535035838, 536084480, 536610815, 537059264, 537108416, 543426499] : List Nat).getD (i - 624) 0
          else
            if i < 672 then
              if i < 656 then
                ([543686594, 547094465, 547989846, 553387968, 553648064, 587495629, 605290432, 605814721, 613154752, 613679040, 614193057, 621390166, 630942821, 631777606, 655112396, 656156749] : List Nat).getD (i - 640) 0
              else
                ([656179151, 662469583, 690071894, 757639510, 765995094, 766095319, 766246848, 767033344, 770550742, 809762752, 839122880, 886833121, 916193257, 920540841, 920614569, 954697715] : List Nat).getD (i - 656) 0
            else
              if i < 688 then
                ([989321211, 996415710, 996444510, 996450271, 996473823, 996522974, 997720063, 1005060095, 1006370816, 1034660214, 1038723414, 1062469632, 1062731453, 1062731712, 1063780351, 1065091072] : List Nat).getD (i - 672) 0
              else
                if i < 704 then
                  ([1067187261, 1067188220, 1071906622, 1071906752, 1072955392, 1073217535, 1073481474, 1073484424, 1073500168, 1073510412, 1073553408, 1073700864, 1073734705, 1073741763, 30, 60] : List Nat).getD (i - 688) 0
                else
                  ([10308, 20608, 30975, 39935, 40927, 64479, 108927, 110551, 129503, 152576, 213024, 214016, 218752, 229408, 230400, 247552] : List Nat).getD (i - 704) 0
        else
          if i < 784 then
            if i < 752 then
              if i < 736 then
                ([251648, 251835, 261632, 262113, 1048609, 1064961, 1069185, 1180704, 1197601, 1201193, 1201313, 1201321, 1201697, 1300129, 1300385, 5658273] : List Nat).getD (i - 720) 0
              else
                ([6553602, 8388640, 8520736, 8586784, 8602656, 8619040, 8619826, 8650751, 9585697, 9590433, 9961472, 15992707, 16515135, 33820808, 34865152, 34865161] : List Nat).getD (i - 736) 0
            else
              if i < 768 then
                ([34885801, 34887305, 35116987, 39080585, 49567627, 50593804, 67108896, 67256352, 67305504, 67334176, 67362848, 67369020, 67371007, 67641344, 68305953, 68310689] : List Nat).getD (i - 752) 0
              else
                ([68419233, 68681728, 75497472, 76021760, 76694561, 77078528, 77078561, 77079553, 77086721, 77217792, 77266944, 77283360, 77284352, 77284384, 77294693, 77296801] : List Nat).getD (i - 768) 0
          else
            if i < 816 then
              if i < 800 then
                ([77329441, 77330081, 77330363, 77331456, 77332096, 77332224, 77332385, 83896324, 84410372, 111113385, 119044109, 153092118, 227125268, 229113919, 269636641, 272891903] : List Nat).getD (i - 784) 0
              else
                ([273810976, 273831457, 273831593, 281151008, 281249568, 302207016, 302239784, 302249984, 302252031, 303038464, 303190057, 303191073, 303191593, 303191713, 306446344, 306599593] : List Nat).getD (i - 800) 0
            else
              if i < 832 then
                ([307385896, 307386025, 307646496, 307647521, 307746688, 307755008, 309745323, 315883520, 316135081, 316135355, 324425389, 349700096, 349922337, 349927073, 349955873, 369250344] : List Nat).getD (i - 816) 0
              else
                if i < 848 then
                  ([369358888, 374822569, 374865577, 379060224, 379282465, 379287209, 379321385, 383145641, 383481385, 383735465, 383743017, 383743649, 383778473, 383778815, 402653232, 402685968] : List Nat).getD (i - 832) 0
                else
                  ([402784288, 402849824, 402883632, 402884144, 402884352, 402884402, 402904752, 402907184, 402908208, 402913340, 402915327, 403948593, 403953329, 406847488, 407076912, 407078704] : List Nat).getD (i - 848) 0
      else
        if i < 1008 then
          if i < 928 then
            if i < 896 then
              if i < 880 then
                ([407109296, 408944640, 409110322, 409174834, 409175826, 411239456, 411272224, 411272752, 411272992, 411273010, 411302960, 415467312, 417335042, 417335090, 417366802, 417366834] : List Nat).getD (i - 864) 0
              else
                ([417367826, 417464352, 417465376, 417465856, 417465906, 417486464, 417529888, 417530880, 417530930, 417531424, 417555456, 417562656, 417563680, 417564478, 417570814, 417574774] : List Nat).getD (i - 880) 0
            else
              if i < 912 then
                ([417589043, 417593266, 417595198, 417595314, 417595378, 417826610, 418530337, 418535073, 418613043, 418631728, 418633393, 418633531, 418633633, 418637619, 419137331, 419399475] : List Nat).getD (i - 896) 0
              else
                ([436207616, 436359208, 436459448, 436467768, 441712640, 441964160, 442799002, 443963067, 444061627, 450254505, 452187962, 452188091, 452412449, 452448256, 452449961, 452449979] : List Nat).getD (i - 912) 0
          else
            if i < 960 then
              if i < 944 then
                ([452450209, 452450227, 452450233, 452450239, 452450299, 452458427, 452460475, 452460543, 452984860, 453244988, 458643133, 460740265, 468158270, 469227455, 469762048, 469983264] : List Nat).getD (i - 928) 0
              else
                ([470017840, 470022144, 475260465, 479454257, 479723569, 479872033, 479945777, 479952945, 479954736, 479970353, 479977520, 479978496, 479978544, 479979057, 479979297, 479979315] : List Nat).getD (i - 944) 0
            else
              if i < 976 then
                ([479983281, 479983664, 479984673, 479984701, 479985663, 484442112, 484663328, 484689714, 485205810, 485738291, 485742515, 486015027, 486164001, 486237235, 486237729, 486268976] : List Nat).getD (i - 960) 0
              else
                if i < 992 then
                  ([486270720, 486778932, 486799412, 486799420, 501460790, 501974838, 509073081, 519831552, 520053793, 520058537, 520343592, 520343612, 520351800, 520353848, 520353854, 520353916] : List Nat).getD (i - 976) 0
                else
                  ([520355772, 520615996, 521295521, 521664572, 521664573, 525598781, 525860480, 525860540, 525860797, 526907454, 528744252, 530055229, 530315325, 530316288, 530316989, 530317117] : List Nat).getD (i - 992) 0
        else
          if i < 1072 then
            if i < 1040 then
              if i < 1024 then
                ([530317311, 530839870, 534249149, 534738601, 534773822, 535033918, 535035648, 535035708, 536084287, 536346301, 536608574, 536608828, 536860607, 536870847, 536881216, 537120768] : List Nat).getD (i - 1008) 0
              else
                ([537122432, 537122752, 537124800, 537130880, 537131072, 537132928, 537132996, 537133005, 537133014, 537133022, 537395264, 538072737, 538181569, 538968001, 546834369, 548143042] : List Nat).getD (i - 1024) 0
            else
              if i < 1056 then
                ([553650244, 587726796, 605583553, 612630464, 614163553, 614165601, 614202593, 614202721, 614203041, 614203169, 614203363, 620496835, 620756963, 621281280, 621543423, 637284295] : List Nat).getD (i - 1040) 0
              else
                ([654573516, 656177164, 656309485, 656309965, 664565965, 664797165, 681836498, 690225110, 694455254, 723818974, 755236820, 766093332, 766225782, 766226262, 767142230, 767295479] : List Nat).getD (i - 1056) 0
          else
            if i < 1104 then
              if i < 1088 then
                ([771489792, 800849920, 840171497, 843579336, 844627625, 844627944, 853016553, 920387584, 920649664, 920649697, 939753520, 943980528, 945855442, 954357408, 954426400, 954441714] : List Nat).getD (i - 1072) 0
              else
                ([954445682, 954459954, 954464304, 954466272, 954466303, 954959730, 955504563, 955514816, 956041155, 956270386, 956301299, 956301311, 971214710, 973340664, 978845689, 989331433] : List Nat).getD (i - 1088) 0
            else
              if i < 1120 then
                ([989845499, 990117852, 996414088, 996442898, 996448284, 996581374, 996596734, 996597726, 996645886, 996646878, 997611519, 1004797952, 1006100479, 1006372831, 1006632959, 1006895040] : List Nat).getD (i - 1104) 0
              else
                if i < 1136 then
                  ([1016816673, 1016823856, 1016849457, 1016856512, 1016856560, 1021575154, 1023108129, 1023148032, 1023404019, 1038845746, 1038876662, 1038876671, 1039663104, 1039921015, 1039925248, 1040166903] : List Nat).getD (i - 1120) 0
                else
                  ([1057224828, 1057749116, 1062731753, 1063518208, 1064090590, 1065122015, 1065353215, 1067188160, 1067188193, 1067974656, 1068083542, 1071382528, 1071644669, 1071644672, 1071904828, 1072431104] : List Nat).getD (i - 1136) 0
  else
    if i < 1728 then
      if i < 1440 then
        if i < 1296 then
          if i < 1216 then
            if i < 1184 then
              if i < 1168 then
                ([1072693247, 1073217536, 1073479679, 1073479682, 1073479683, 1073479684, 1073479688, 1073479692, 1073479693, 1073479710, 1073479713, 1073479740, 1073479935, 1073480063, 1073480703, 1073489988] : List Nat).getD (i - 1152) 0
              else
                ([1073500297, 1073610784, 1073611808, 1073612288, 1073627168, 1073628160, 1073632297, 1073632808, 1073632928, 1073632936, 1073676320, 1073677312, 1073677856, 1073693729, 1073698473, 1073701920] : List Nat).getD (i - 1168) 0
            else
              if i < 1200 then
                ([1073705000, 1073706624, 1073706657, 1073710128, 1073727283, 1073729536, 1073729592, 1073731257, 1073731497, 1073731506, 1073731507, 1073735424, 1073735457, 1073739707, 1073739816, 1073740833] : List Nat).getD (i - 1184) 0
              else
                ([1073741759, 1073741811, 1073741819, 1073741821, 3, 13, 22, 33, 41, 50, 193, 322, 962, 1024, 1025, 1664] : List Nat).getD (i - 1200) 0
          else
            if i < 1248 then
              if i < 1232 then
                ([1665, 1792, 1794, 1984, 4736, 4744, 6348, 20617, 24576, 24577, 30720, 30732, 30912, 32719, 33536, 33554] : List Nat).getD (i - 1216) 0
              else
                ([35158, 38912, 38940, 39872, 73728, 98560, 98578, 108544, 108564, 108864, 113630, 131072, 131104, 132096, 147456, 148512] : List Nat).getD (i - 1232) 0
            else
              if i < 1264 then
                ([148513, 148992, 151592, 153088, 153248, 196608, 197664, 198144, 221216, 222240, 222720, 225280, 226304, 226985, 229424, 230912] : List Nat).getD (i - 1248) 0
              else
                if i < 1280 then
                  ([231200, 253952, 255795, 260128, 261181, 261821, 261950, 262121, 262130, 262140, 1049601, 1201793, 1270784, 1296161, 1309729, 1310719] : List Nat).getD (i - 1264) 0
                else
                  ([1310849, 1331337, 1463937, 1463977, 1572865, 1835009, 4195840, 4457088, 5505024, 5505025, 5527177, 5654177, 5658240, 6292226, 8389632, 8454144] : List Nat).getD (i - 1280) 0
        else
          if i < 1360 then
            if i < 1328 then
              if i < 1312 then
                ([8607392, 8610816, 8610849, 8649760, 8912896, 9634848, 9961473, 10109985, 10159137, 10183681, 10183713, 10486018, 11010050, 14419585, 14680064, 14680066] : List Nat).getD (i - 1296) 0
              else
                ([14878498, 14911234, 14911282, 16242619, 16254723, 16515072, 16777215, 34623497, 34755625, 34885640, 34885760, 34886281, 35016841, 35016873, 35017865, 35018368] : List Nat).getD (i - 1312) 0
            else
              if i < 1344 then
                ([35116937, 39080073, 39212681, 39212713, 43472041, 50337804, 67133440, 67182592, 67331072, 67331105, 67335840, 67364640, 68378656, 68681729, 68838433, 68902945] : List Nat).getD (i - 1328) 0
              else
                ([68903937, 68903969, 75695136, 75718688, 76227616, 76242976, 76243968, 76244001, 76699297, 76743712, 76768288, 76797857, 77070337, 77070368, 77071360, 77072323] : List Nat).getD (i - 1344) 0
          else
            if i < 1392 then
              if i < 1376 then
                ([77094912, 77095969, 77101261, 77110238, 77135872, 77144065, 77145121, 77160481, 77161473, 77179222, 77201440, 77202432, 77202465, 77202944, 77217825, 77218848] : List Nat).getD (i - 1360) 0
              else
                ([77219361, 77221888, 77222945, 77223593, 77227041, 77266977, 77268512, 77276192, 77276193, 77289120, 77292545, 77292579, 77292585, 77292589, 77292595, 77292599] : List Nat).getD (i - 1376) 0
            else
              if i < 1408 then
                ([77292605, 77292769, 77292899, 77293217, 77293345, 77293347, 77293537, 77293567, 77295648, 77296681, 77296809, 77297185, 77297280, 77297312, 77298721, 77298733] : List Nat).getD (i - 1392) 0
              else
                if i < 1424 then
                  ([77298913, 77298943, 77299695, 77299712, 77300768, 77301536, 77301537, 77301554, 77317921, 77324320, 77325361, 77325601, 77325619, 77325857, 77326080, 77326112] : List Nat).getD (i - 1408) 0
                else
                  ([77327393, 77327413, 77327713, 77327743, 77328375, 77330209, 77330464, 77330465, 77330492, 77331488, 77331967, 77332001, 77332157, 77332287, 77332457, 77332467] : List Nat).getD (i - 1424) 0
      else
        if i < 1584 then
          if i < 1504 then
            if i < 1472 then
              if i < 1456 then
                ([77332477, 81749665, 83584803, 83846179, 102527113, 117440512, 117440524, 117667884, 117700620, 117700668, 118771849, 118782093, 119275520, 119537663, 127630381, 127886381] : List Nat).getD (i - 1440) 0
              else
                ([133955599, 134316048, 136347922, 144703488, 144703506, 144934194, 144934674, 144934706, 148997906, 151029780, 179687835, 211543089, 212443410, 213640499, 218103808, 218103828] : List Nat).getD (i - 1456) 0
            else
              if i < 1488 then
                ([218359860, 218363924, 218363964, 228322357, 228698390, 229113856, 229375999, 230384695, 234618903, 251787292, 263979039, 268435456, 268568096, 268582944, 268587040, 268588704] : List Nat).getD (i - 1472) 0
              else
                ([268632096, 268664864, 268666656, 268695584, 272629792, 272630272, 272761888, 272778784, 272782880, 272782976, 272783017, 272827936, 272852512, 272860704, 272860928, 272860978] : List Nat).getD (i - 1488) 0
          else
            if i < 1536 then
              if i < 1520 then
                ([272891424, 273678336, 273826849, 273831552, 273934113, 274073249, 274093729, 274093737, 277021728, 281018368, 281216032, 281245344, 283248418, 301989928, 301993992, 302120992] : List Nat).getD (i - 1504) 0
              else
                ([302137376, 302142504, 302143016, 302143104, 302143145, 302215208, 302216232, 302241576, 302250044, 303186977, 303191040, 303191680, 303289385, 303290153, 303299625, 303321225] : List Nat).getD (i - 1520) 0
            else
              if i < 1552 then
                ([303452200, 303452201, 303453353, 303453865, 306184192, 306316832, 306335784, 306337448, 306446120, 306446336, 306583208, 306598568, 306599560, 307384360, 307385385, 307496577] : List Nat).getD (i - 1536) 0
              else
                if i < 1568 then
                  ([307496617, 307499656, 307499689, 307500681, 307515400, 307515520, 307516073, 307517065, 307517097, 307626016, 307627040, 307627520, 307627561, 307642400, 307643392, 307643433] : List Nat).getD (i - 1552) 0
                else
                  ([307643937, 307646633, 307647144, 307647145, 307647488, 307647528, 307647657, 307648000, 307648032, 307648041, 307648129, 307648136, 307648137, 307648171, 307648173, 307648187] : List Nat).getD (i - 1568) 0
        else
          if i < 1648 then
            if i < 1616 then
              if i < 1600 then
                ([307648189, 307648233, 307648425, 307648427, 307648489, 307648511, 307658477, 307681193, 307681211, 307683327, 307717120, 307726080, 307744808, 307746489, 307746600, 307754921] : List Nat).getD (i - 1584) 0
              else
                ([307756733, 307756969, 307757033, 309745579, 310596648, 311645225, 316081184, 316100648, 316101672, 316102272, 316102304, 316110505, 316561065, 318133929, 318133931, 318199723] : List Nat).getD (i - 1600) 0
            else
              if i < 1632 then
                ([318232491, 318232507, 318658219, 335765536, 339961376, 345505792, 345636896, 345728545, 345732129, 345732769, 345760801, 345761569, 345766945, 369098752, 369319968, 369325736] : List Nat).getD (i - 1616) 0
              else
                ([374603776, 374824992, 375289513, 379286561, 381908520, 383211177, 383219369, 383516713, 383714848, 383738921, 383739425, 383741992, 383743616, 386037804, 391534249, 391534253] : List Nat).getD (i - 1632) 0
          else
            if i < 1680 then
              if i < 1664 then
                ([391544493, 392058541, 402905008, 411272192, 411272960, 411292720, 411293360, 413237522, 413368368, 413368370, 413369650, 413370162, 415465520, 415466544, 417431568, 417431808] : List Nat).getD (i - 1648) 0
              else
                ([417432370, 417433362, 417433394, 417562930, 417563442, 417563648, 417563698, 417563954, 417564160, 417564192, 417564210, 417564418, 417564434, 417564467, 417564470, 417564475] : List Nat).getD (i - 1664) 0
            else
              if i < 1696 then
                ([417564530, 417564594, 417564595, 417564658, 417564671, 417568690, 417568698, 417580851, 417583152, 417584816, 417584954, 417826738, 418595873, 418627632, 418628657, 418629376] : List Nat).getD (i - 1680) 0
              else
                if i < 1712 then
                  ([418629409, 418875186, 418875187, 418891699, 418895794, 436437040, 437507129, 437768377, 441865913, 441898681, 441931433, 441942064, 441962552, 441964208, 441964457, 441964475] : List Nat).getD (i - 1696) 0
                else
                  ([441974457, 443863963, 443963049, 445797417, 450320041, 450887680, 451039272, 451118898, 451139514, 451149626, 451385274, 452088873, 452219017, 452219067, 452349992, 452351616] : List Nat).getD (i - 1712) 0
    else
      if i < 2016 then
        if i < 1872 then
          if i < 1792 then
            if i < 1760 then
              if i < 1744 then
                ([452351915, 452351931, 452384699, 452417211, 452429627, 452446003, 452448315, 452449337, 452450098, 452450107, 452450232, 452450234, 452984832, 453171260, 453220412, 453244956] : List Nat).getD (i - 1728) 0
              else
                ([457480860, 458643113, 458677949, 459315998, 467902270, 469499935, 479983537, 508974761, 509081273, 518256442, 519460521, 519829307, 519984809, 520062770, 520087347, 520124428] : List Nat).getD (i - 1744) 0
            else
              if i < 1776 then
                ([520124476, 520132636, 520132668, 520157212, 520202260, 520202300, 520206364, 520224800, 520241184, 520245248, 520245308, 520246912, 520290336, 520314880, 520314940, 520315904] : List Nat).getD (i - 1760) 0
              else
                ([520319016, 520323072, 520323132, 520324864, 520347696, 520353804, 520353812, 520353820, 520353853, 520354045, 520354174, 520354814, 520354877, 520355388, 520355517, 520355646] : List Nat).getD (i - 1776) 0
          else
            if i < 1824 then
              if i < 1808 then
                ([520355836, 521142272, 521290785, 521294889, 521425033, 521926717, 522188861, 524288000, 524420640, 524548156, 524549820, 524549948, 524810940, 525598269, 525750312, 525751936] : List Nat).getD (i - 1792) 0
              else
                ([525817513, 525820961, 525825705, 525829680, 525850281, 525850301, 525850537, 525858877, 525859901, 525860412, 525860863, 526646078, 528220191, 528482304, 528679968, 529266748] : List Nat).getD (i - 1808) 0
            else
              if i < 1840 then
                ([530207785, 530277437, 530281513, 530285616, 530310193, 531363902, 532938300, 534140585, 534206121, 534511165, 534511616, 534664873, 534733857, 534771772, 534772797, 534926888] : List Nat).getD (i - 1824) 0
              else
                if i < 1856 then
                  ([534996000, 535004990, 535025466, 535029554, 535034940, 535035452, 535035903, 535560222, 536237759, 536315698, 536336319, 536346430, 536346624, 536568865, 536577842, 536602419] : List Nat).getD (i - 1840) 0
                else
                  ([536606780, 536607805, 536608801, 536608809, 536608818, 536639743, 536648703, 536717695, 536741439, 536757311, 536760383, 536762025, 536806463, 536830015, 536831009, 536835775] : List Nat).getD (i - 1856) 0
        else
          if i < 1936 then
            if i < 1904 then
              if i < 1888 then
                ([536838207, 536839986, 536864575, 536868924, 536869951, 536870591, 536870719, 536871104, 536871232, 536871872, 536877248, 536903616, 536906048, 536911808, 536935360, 536981440] : List Nat).getD (i - 1872) 0
              else
                ([536984512, 537000384, 537003520, 537019392, 537022464, 537024448, 537034432, 537068544, 537092096, 537094080, 537097856, 537099456, 537100288, 537102272, 537112384, 537122560] : List Nat).getD (i - 1888) 0
            else
              if i < 1920 then
                ([537126656, 537128256, 537131456, 537132224, 537132352, 537132480, 537132544, 537132736, 537132864, 537132993, 537132994, 537133024, 537133025, 537133033, 537133042, 537133052] : List Nat).getD (i - 1904) 0
              else
                ([537133248, 537919488, 538068001, 538072704, 538705920, 538707907, 538736845, 538968063, 538968386, 542377921, 543424512, 543464414, 543686655, 544998339, 545259520, 545457184] : List Nat).getD (i - 1920) 0
          else
            if i < 1968 then
              if i < 1952 then
                ([547880960, 547882947, 548143103, 549192131, 551552962, 552338370, 553386179, 553386307, 553386947, 553387009, 553387649, 553387778, 553418703, 553426911, 553496535, 553535459] : List Nat).getD (i - 1936) 0
              else
                ([553539523, 553584611, 553609155, 553617347, 553646080, 571756681, 571766985, 587464704, 587504606, 587726847, 589043917, 603725775, 603979776, 604200992, 605290465, 612630496] : List Nat).getD (i - 1952) 0
            else
              if i < 1984 then
                ([613941281, 613943232, 613943233, 613943265, 613972160, 613972161, 613972193, 613973953, 613981120, 613981153, 614050112, 614050145, 614051777, 614070721, 614073888, 614089761] : List Nat).getD (i - 1968) 0
              else
                if i < 2000 then
                  ([614092832, 614094464, 614138912, 614162464, 614163456, 614163681, 614163809, 614164001, 614167585, 614168545, 614170337, 614170593, 614170656, 614172416, 614196257, 614197217] : List Nat).getD (i - 1984) 0
                else
                  ([614199137, 614199265, 614202849, 614203168, 614203329, 614203369, 614203373, 614203379, 614203383, 614203389, 614425825, 616260963, 620494848, 620717089, 620756991, 621291647] : List Nat).getD (i - 2000) 0
      else
        if i < 2160 then
          if i < 2080 then
            if i < 2048 then
              if i < 2032 then
                ([621312205, 622602437, 654342348, 656146637, 656152781, 656167049, 656171009, 656210911, 656275935, 656373997, 656374989, 656406733, 664535040, 664757281, 664797183, 666663375] : List Nat).getD (i - 2016) 0
              else
                ([670826496, 670828495, 670857423, 671055855, 671088591, 671088639, 681683282, 689963008, 690002910, 690225151, 698911062, 704417751, 755083604, 765985110, 766019926, 766058496] : List Nat).getD (i - 2032) 0
            else
              if i < 2064 then
                ([766083346, 766098398, 766114271, 766241142, 766242134, 766245206, 767255585, 767295487, 767404503, 771491799, 771598679, 771747831, 771751895, 771751935, 792525279, 799914462] : List Nat).getD (i - 2048) 0
              else
                ([800880863, 800958815, 801111551, 801112031, 801112063, 805175263, 805568448, 805568480, 809500672, 809633312, 810811361, 818151392, 821954531, 838860800, 839012392, 840061993] : List Nat).getD (i - 2064) 0
          else
            if i < 2112 then
              if i < 2096 then
                ([843317224, 843357128, 844517416, 844519040, 844519145, 844529385, 844554217, 844584617, 844588065, 844592809, 844597024, 844617385, 844617705, 844625960, 844627936, 844627937] : List Nat).getD (i - 2080) 0
              else
                ([844627967, 845043433, 846616233, 852907689, 852973225, 855005163, 855375872, 855377859, 855529129, 855637995, 855638015, 861296297, 861298413, 882638817, 906231784, 911627945] : List Nat).getD (i - 2096) 0
            else
              if i < 2128 then
                ([911736809, 920609825, 922712043, 924743917, 928776192, 928807117, 928929449, 929038317, 929038335, 937393901, 939425775, 948143152, 954433584, 954435328, 954435442, 954451762] : List Nat).getD (i - 2112) 0
              else
                if i < 2144 then
                  ([954455858, 954456050, 954697522, 955483954, 955500339, 955504562, 955514866, 955746291, 978736809, 978835129, 988020730, 989300530, 989331442, 989895644, 996411391, 996669440] : List Nat).getD (i - 2128) 0
                else
                  ([997497822, 997644219, 998022111, 1004837854, 1005029170, 1005060094, 1005362142, 1005999785, 1006098363, 1006410719, 1006559231, 1006608383, 1006632927, 1021544242, 1024174196, 1038624836] : List Nat).getD (i - 2144) 0
        else
          if i < 2240 then
            if i < 2192 then
              if i < 2176 then
                ([1057117864, 1057186848, 1057195824, 1057224956, 1057225084, 1057225724, 1057225788, 1057226428, 1057226556, 1057226720, 1057226728, 1057226736, 1057226751, 1057486908, 1057487100, 1058273340] : List Nat).getD (i - 2160) 0
              else
                ([1058275325, 1058830541, 1059059772, 1059061757, 1059061759, 1059322238, 1061421052, 1062721465, 1062729788, 1062731772, 1063255805, 1063558110, 1063778364, 1063780350, 1064720041, 1064828927] : List Nat).getD (i - 2176) 0
            else
              if i < 2208 then
                ([1065130975, 1065287679, 1065352191, 1065353183, 1065613372, 1065615356, 1067148321, 1067188224, 1067449597, 1068234812, 1068236798, 1068236799, 1069023232, 1069284735, 1069285376, 1069545983] : List Nat).getD (i - 2192) 0
              else
                if i < 2224 then
                  ([1071875890, 1071906802, 1071906812, 1072168958, 1072430974, 1072471006, 1072676862, 1072692222, 1072693214, 1073108649, 1073207227, 1073479702, 1073479721, 1073479730, 1073479873, 1073480002] : List Nat).getD (i - 2208) 0
                else
                  ([1073480642, 1073480705, 1073481345, 1073481664, 1073483784, 1073486028, 1073486079, 1073504257, 1073510592, 1073512399, 1073512447, 1073513234, 1073514838, 1073514879, 1073518620, 1073519552] : List Nat).getD (i - 2224) 0
          else
            if i < 2272 then
              if i < 2256 then
                ([1073520607, 1073520639, 1073544159, 1073544191, 1073545183, 1073545216, 1073578258, 1073588244, 1073588544, 1073590231, 1073590271, 1073593310, 1073593343, 1073594335, 1073609183, 1073609215] : List Nat).getD (i - 2240) 0
              else
                ([1073609695, 1073610752, 1073627136, 1073628705, 1073632959, 1073633259, 1073633279, 1073643245, 1073643263, 1073668095, 1073676288, 1073701951, 1073702433, 1073702883, 1073702911, 1073706025] : List Nat).getD (i - 2256) 0
            else
              if i < 2288 then
                ([1073708269, 1073708287, 1073710640, 1073710896, 1073710911, 1073711091, 1073711103, 1073717246, 1073717247, 1073721206, 1073721215, 1073731386, 1073733680, 1073735474, 1073737079, 1073737087] : List Nat).getD (i - 2272) 0
              else
                if i < 2304 then
                  ([1073739824, 1073739839, 1073740029, 1073740031, 1073740158, 1073740159, 1073740798, 1073740799, 1073740860, 1073741372, 1073741481, 1073741500, 1073741618, 1073741628, 1073741631, 1073741773] : List Nat).getD (i - 2288) 0
                else
                  ([1073741782, 1073741790, 1073741792, 1073741800, 1073741808, 1073741822] : List Nat).getD (i - 2304) 0

def w3_0 := unpackStates codebook 45 [17871409231262117636,5909286842179670274,17803573760575361028,3553905603183116803,311365642727002880,6198078995825165296,145503952866247667,1806787884159144704,6414365027671961090,10161230183760265869,325388393154347522,17511234509435569265,5837730561019498755,217411940326244354,73447393915668813,288274435587446530,7422496317362014489,6715158171004704546,3459890422446509316,144398449831057153,311313527626662994,73099949969113444,292196320633186050,166921276715630953,144417614289507175,6855125357743776359,18507316135015]

def w4_0 := unpackStates codebook 96 [1441157026146373125,504706623550325011,13692636158146642920,1472983854864400388,1298011980973606681,360344122610155560,144435145998426650,8728820512191812690,2023363087517810690,1657897521652367873,4705161215939313955,389282096199370077,437975072377752919,1464235032754258513,23926622856043027,1441154084395806469,213926479891858428,144417639672971603,2522019987544151040,147587789477645842,81909228171957248,2522018338328302082,1657888785692754433,144435145998402324,81909228172088402,564056126935554,505004591159529748,1735011966903398912,144398553173721601,1441154084143436800,132878179273605561,564406282879489,256727169026298644,5910695239600833025,4707459331774248498,325721523696185856,21399945140777472,1441154084395806725,384500315778515965,611436181520899,150877270494085667,350160370566046464,219207455681432835,5549283387887321601,15926135667367804930,2619130155889394436,647664223912460,1230608606869684244,647625569206861,23926622856043043,79116458721877780,567323523284994,3942999021196067,360290173558901509,1807069360364389361,1946404995955950081,2239516078390121585,1441154496980868609,123589505042154485,564475002356225]

def w4_1 := unpackStates codebook 96 [1807069754232604677,144398600418361857,1441154084122399744,85590383186215821,2522018338345081858,4685067433898944001,13925501961995239772,1441256550656258564,79164860727558657,564158030741506,2522119149765906181,564586671506017,99945606998469396,144424171764776962,1441154085742052608,1801887373655671065,144505751010804225,3316056709236593664,144424236742738275,2522018340256613632,336083927147086337,9229001546507943938,284593191720693761,144402087931806209,1441154084140291072,287987408576859395,26459880802334722,146336351887974691,81909228325508096,9877521570689318997,74179737379012871,564066461679618,158189052892395284,1441154084203336704,543831645271164144,564475002356225,145116950878510642,335838130161656576,9593511639972511746,3602973165266928129,4714777680383442971,669752911344128,72553559684022819,564108052398082,10165750267488942100,286626274586263811,1326016997097474,1441154086442489364,101634456850661736,7601529575178335,554262712084041507,2522018007381901314,286017060340892241,2522018023941013506,26750168716150739,7422496385695581746,642960353302499905,83662507404865]

def w4_2 := unpackStates codebook 96 [13128556271777481733,8008244600499208196,14561263668271710303,121598375350108423,3602889348428791903,144424162403111546,144398548572898560,4108690243653800960,144424236742738275,360290184497337344,360290173537420002,360290173537420204,117662037856819531,256430386752651545,2090520156534276098,73171487112180262,144398549415952386,437975072370136064,543532041287762513,79098334010147329,72540294759120898,144424162839298050,1441154084500014336,17871994161532568003,72906356968915459,1657888833284695810,866104099715220244,7422496446165554945,121056672633420052,1657897629026550273,1462569482890379555,1664956525132796163,2525981944903239971,3602885788710666753,2551112383561031447,2553842469653808728,2522053389473809540,14123741580554469872,2896410981337071620,343454788367098624,1671511670012646400,425515321463884,685146068120867,5986409814748885780,145181864678902529,77687312733508608,15286100322366016535,3602935854886046722,3602881678420214444,1441158062055359172,76904262770635538,2522031261817771778,113999117998377991,72503184093872641,1657888787365429250,78834983829131540,3625968355176087554,514254842884194422,1657888740187897932,10161641392536161285,17511402756198672898,8606829059]

def w4_3 := unpackStates codebook 96 [360295675378004741,14484983806605460719,144418653318748163,1806230425093406727,1657888918832873985,5482906145746126356,438000361142819845,12538668987918516737,1470146007484596228,144511099437777213,81934515731567639,1671398435484493570,506958423960724300,5083604914012225,4688848646647747107,185546985281237504,204405808722948608,779768500466176,2900619512112150066,2522058749609182464,79098716262262023,185212738715588354,1972528281617664,360295675378240005,3602881832233796597,72561177728974855,453114772848642,2025300445364771,360295675378069509,7135109214736811916,6476273812645377,3602882614723088946,1306888395756339207,1213212125442474023,430123796214272,145116950626837042,1441159587290152967,73358402193064216,1447628009028976642,146670453216380073,1972530387877895,512041465666666772,3606047395282035456,17524069397243626130,15290283697563107330,17307896341731606530,5910748011833720833,746783147912769,2522023892223030834,14353535289639593223,6715430000825335816,149744717714756608,144398600166713351,13260004689257299975,255866251505697026,6564081140763132417,2]

def w4_4 := unpackStates codebook 96 [360290188541512965,1297340157932804144,11026219589223776270,77427608861627140,144423058311282690,1441154084105688064,95442007371088344,1441154084396859394,1370209212991537665,23646101697462785,1441154084106757125,114019355833991566,144401740039455233,14561263503803945984,8503360231840022785,564152606393600,77687102179016980,78815183996220930,144398403538059266,564152575067392,360290173910619141,7495397163436343936,77687304025669912,73102581139770887,1441154084480745474,1729900148366771969,145231218231738881,2522018094790213639,6476273811587530,18386064343306802,144405128768681522,3603484437616595968,555090651792867330,144405137358586369,3602881905240708096,13120111624891596895,72502982146654471,564082601361410,13264226811119967764,74231414425518343,564082651693058,13120111623044315924,81909428676331779,564082685247490,6495035096216573972,13792282602045442,3602909603464282403,3603304392561878786,2522017997785333855,567219738116719,74235812474520099,564082718801922,13768629969385324820,73358402193064199,564082752356354,13912745157461923348,74241310030168327,564057150324738,14128917939575309076,72542564565254407,1067631479363330,77427608861788707,16293981698]

def w4_5 := unpackStates codebook 44 [1441154096056960517,156501272463017737,4705207574474138450,3625980657324601938,7422361211569792775,16154975094488262449,16299090039545135112,13777074248251211784,8516869883499249668,2553070614559732224,3602951497396782871,1306888644445014798,3689011440745709958,2522031399243624960,3602884878170873607,360293190171033676,360290176460718478,153966820878975256,504967241184641146,2469533214377216,8805420180206326292,0]

def w5_0 := unpackStates codebook 96 [434882159094979589,1513211678534403026,116255762568839449,275570599303129860,79117558233504004,73000013042550530,26459760342925314,144534256625017139,294141359272174592,669821630808323,84200600488738084,2594075589105418242,3114543707081212578,564157443211777,518758549883519765,1972528877994085,438256568836888853,288766963596001560,433058073532301611,1802647140485431576,504967315457049089,432347767948842240,432347767948837270,294242514339432498,76848256394592537,3674952766425667330,504967315457068039,432347767948842240,6419036852494489422,72906507209015555,2594078338569994692,144424305462214955,1513211149850911744,72925108947583237,1513211142351103751,1731094196632289561,504724216751325697,78819611168342030,2451931932498722818,4766529154424771840,341713941804970242,9642717650039552,1811572958716606244,144551720565867009,1023161546886427392,144398549417000994,3681413544026641664,4755845484176744983,518758528411959330,26249741276938353,14431095013515842,506095396858300211,3675009060562010146,504967315457065223,4683745816186590464,938156157623673856,361658047728387336,1443688476331737347,2524552579419744516,15870976471159348229,101334440743612929,1811313504859784754,5308929]

def w5_1 := unpackStates codebook 96 [5837229174104001797,116552957025460992,217585517452133125,14061092370158064641,217602148588978433,1807072292555068681,1731093098362503681,2236164784113385985,72904007890240001,564182677520386,79117558233504036,217305098802431746,504967220967768577,564182746007040,1513211678165159701,6125233043333055236,115162854486852096,564183213015553,1811572958716619300,129480693209104897,1513211678638544128,2239696400726229251,144424241038033409,564152646303751,564062484484102,11391010841110447125,347065243387626241,72925108745863940,432353544276930562,1513211678165565917,635518173905668,14201257008589551396,230832570680541953,144398549147189761,453114771739904,2042892631409203,564062417443078,432347767596352277,1513211678165304794,15782301956850188547,12399817157641438213,422219062169371395,253632043794105092,218555449581109507,7143835313750671873,72904007890240001,564063123079170,6791991196635038741,4113193843286025216,2738473437147300099,1315614139966750738,5170122717610496,4755816883136434739,2468535552316669973,432365364050072832,432347767596386811,1513211678169367691,217321771798430519,11962124672998310401,144417975116890114,6202864422583608320,34623840202140675,1513211678165236245,16218869641651619035,218447671705273090,564157443211777,5122000159810732053,131331]

def w5_2 := unpackStates codebook 96 [564062431681030,3969078655203885589,72952686697382147,564259986931714,195664691266156836,564243342557697,102777948951616548,3674939842902622210,564621551337993,5859748547655303475,7003942250325496174,11034945158800146434,144430902531981569,3108609651407397888,564157443211777,193959349553594660,216670951075610883,144400206752907777,1811572958718534656,144400284062319105,564062377350400,9517513396124333077,201277698125923075,72965880836915459,1972528978657282,1230890103254120725,72821845199552771,504967401356396290,1513217179986433280,5837532631864050029,564153148245762,146688144102726948,1972530388926471,9440163844134207780,4758986492079112196,17528572997139432082,17312399929716637698,5910765604020813825,746851868438097,3674945397098313282,9314007306880443655,171457844799995905,1513253485362282503,2239696419785081241,144534192200811009,1972528877993991,522980605546273045,432401669418980608,1513211678165565918,126984796948726532,72905189006246401,564063324405762,222083765231534884,746851863560705,564182676332294,564062417444102,15998474756378657557,222083765231617029,291186988689064449,291188088200364291,291189187711992067,288963776177373443,291196884293386527,131331]

def w5_3 := unpackStates codebook 96 [564062417751046,564062484351238,13268730410747233301,144400051781894402,72906442231119879,1972528206905346,564062484407302,10170253867116332053,144400051781894403,114002869870788615,79099120005939713,144398402599583746,1513217179986236672,1731094196548343856,73469968364077569,5838077311009689106,1811663118673313794,144415376577397249,1739515386175497239,5910695239869268481,1513293068600636994,270785524782989593,5982492244786107141,564131673408001,564062417447174,6270699561258386197,217321771803411260,2594166849004372570,144424305462214943,1513211679507551488,1390790949789106457,72494126276280833,2594075589088641026,124170047181619640,144398690881110529,1379227394494374912,23646101965898241,15350068530158572309,4113193843279725572,144400051781894403,77412236435783687,72906433909620738,564063223742466,564062484363270,222083765231617045,233149267417629185,144400331306959361,1513211678165570816,76882251094232068,2594075588736319490,144417708392448281,6071415307812021248,564062377350400,82190701807469845,504967259622495234,1513217179985712384,144436245504791299,23716465932894231,438256568836888853,6053402103269949715,4683751317654672640,4755816629764429056,283733375006670932,232521420540805892,1370786203288207873,217304003585769985,4277101322568193,564062417756934,145240001423399174,144443959331849728,144399978946037248,0]

def w5_4 := unpackStates codebook 96 [564062417758214,564182676532998,564062417758470,564062417758726,1513211678165581574,470649250838020928,217012899191849219,72906163963822593,564063542509570,3969078655203885589,72952686697382147,622375189413890,84763550442139940,2594075589155749890,86413097023179011,162692548371021851,2406015005380864,568354053105710387,2243918686172938242,564234752623105,3675501500019247395,564062459991296,5410230535962442005,72959283767148803,564063324405762,82190701807797013,17600630591177365250,2042892910723074,427848561787710771,72941601420286980,72906462833541122,84728391554957314,432347767598481410,432347767596386988,432347767596386989,432347767596386990,1513211678165566374,72925108745863940,217310428856846082,218428597822554625,144399979119641089,432353269415875840,1513211678165566403,72925108745863940,217310433151813378,1226111535592505857,564062953931265,564062417760518,564259985945350,214209054380196644,215351446961455880,72906507209015555,564152595972098,770685083421114660,770966558313874180,771248033290584836,428974461610427140,72941601420282884,432767794879528962,1513211678536499202,1731094196632289561,217584374755885569,3532234250256392722,230528016549347330,2594075610362179074,157913049687261465,2594081092569137159,1657919717706438659,3675067323620196915,504972757180636423,7705189750016]

def w5_5 := unpackStates codebook 96 [659719945771526,564062417452806,17583741825213072149,2243918524219327489,144450560949486081,12683825410602116096,15854359546814334210,222083765231617284,362121981354705158,10592751187281445123,217592015502705155,217584379050852865,144403273359557121,12696491784218420224,217585504332284417,144403273359557121,144399983243298304,647625306605056,11318953247072527381,866121593116492546,144398540557255169,86412827732157440,1513211678838489090,435746353725899587,144403333489099265,3674939522019431680,3602882292617314817,2594075589709398018,564204084003078,73176923003834657,2594075589004754946,361397403192787457,73749832627519747,144505532018196482,442478671997510656,72907413805335041,144399968769474562,3675040654374999296,564586939941473,135131078598929188,72941601420280223,5266115349500329986,144400116206403889,564062432400640,1513211678165156373,12688047533793149833,201559173102633734,80835085556908291,144399976788983810,564062409397504,1513211678165288981,3824963467128013254,1945839967154602285,216961222145360384,72904179688931841,144399970044542978,4683745816255993088,18295882227328000,216683045703516467,72903818911678977,144399969222459394,4781699107880506624,3674939998324392323,144398446067974767,85889450356585216,2594075590716030978,142747395644523240,13691506990289781249,2594075588729185281,266314910420501225,513]

def w5_6 := unpackStates codebook 96 [564056679581702,635518173916452,15214285449771262244,72572320098681089,4683745850615398402,635526948401920,123325622251515172,652023884153345,121371790089167667,6499538803679756290,162694898925109250,109549992447852800,3674939503047540738,5487074514552619482,13925693114854430018,10683101278176935938,15799190450222530563,162692544243826689,5837715500117853364,5837999174453363689,5859835149903005915,5838007970563163329,409635189997766059,647763020395671121,685762105068552017,9390288387325921361,26531215620391425,1067909258511170,1554992909622082,5862580889607246658,17092005419937780080,4755803822993965569,9458122177987674206,3674939511234822145,3674939062280585816,158470559024293915,3602923966337984625,2594117443995566556,143028870621233621,144398849794900481,2594075588710441984,72596509354492191,4755803411920977922,3108609653013151838,564475270791681,189753716755208484,513]

def w5_7 := unpackStates codebook 96 [2619971286642001926,115758783229133200,356668377950335744,6629863058040685057,691811857302338,6629862855574292771,12412483743139451187,14141865787618623490,1311391940641685506,1513253674340843571,11463068435148374505,142167953016685314,216652259377938691,144415595620729345,82190701806429184,72904905538407938,144409864038580226,9458122176038380544,5990913414865813505,144410145307230721,5990913412916519936,144400477335847425,564062398649600,4755803409871908117,2594075963201421723,488382174370791824,73041747139232003,9017332364123242590,564234752623105,870602111573195797,144403414741287229,564075262448896,1513211678215471125,15065948137044967861,329630287505982977,7206215791312765190,564075838833153,442478672002429205,144449512977465857,162694898787951616,564075262514432,1513211678215481109,3248502714824786386,73786026350412180,564500907753474,7134569324462802468,564157443211777,169785486085541156,2594075588729316352,72877984331202864,564065355431938,11034944995571767332,72515145494036740,2594075590363709442,143591820574656410,564312062034433,13052557628633443108,72574519121936643,564056245403650,7504122887712964644,101652050101666305,564057369477122,12624434189117359652,3674939882360275457,1090519561]

def w5_8 := unpackStates codebook 96 [4755894669387433990,281845907304087579,6791991537821642833,273384770178859520,171474335936758272,273086802543588096,10242311624382939138,74263368982200578,564069432295426,163256740623943971,14930277198302425856,566880704135682,4684362637545418803,185564577467286016,15446293389791019520,34412514973729282,779837258428482,833713331401026,18315884292496947,6360248297906659620,1513253734470385666,2666452036832265759,16218869800585330690,113457505392199169,432796454189400326,144403797345567233,3104423802059170816,564204084003078,4683763412287821089,144424241038766592,144449529809272839,564406972121102,2594075588761028117,114036948020035981,564153148244481,13268730410747138084,72542633284731137,564057386254338,77445201047671588,428818143903746,3693514992529792065,4755816883138871808,4755805403793588657,1311391923075940436,112613081706790926,144419752830370982,432479924545139521,432347767596452556,432347767596452557,1513211678165477952,231114045657252681,72905098811933185,564063039193090,2594075588710827285,144446295694770481,2594075588727743488,146651916020089116,0]

def w5_9 := unpackStates codebook 96 [86412856555552773,357247820576718875,158470422444310530,2594075589206081576,84200600488707976,564056178294786,231958471409533220,72903771667038721,564063475400706,1513211678165150997,437153728609453580,73748256726712833,564255675187202,210301390055095588,564075838833153,211162307664019748,438256817948262402,77445201047651488,432360965999427586,4683745815834199262,144399983243560448,144399983125464576,432347767646655744,4755830897662821115,564075286560770,564062434545414,564062434264326,9657406459549713173,222083765231617286,362125279889588486,73749832627519747,72907544578097154,72907562965925890,217168952466735106,144399983414608385,432347767646655744,564062409393064,4041136249241797909,73749832627519747,72907529361162242,564075437555714,442478671999009557,217592049862443521,217592054157410817,217592058452378113,217592062747345409,13187951108309385729,144400116206403842,432347767646655744,432347767596452565,564061964403626,80822900768178980,564075286560770,564062434088966,15422013982583948053,14197034883938977034,222083765231617283,363339140726653190,363340240238280963,363341339749908739,363342439261536515,363343538773164291,361350124192006403,73749832627519747,72907563167252482,72907563184029698,72907544594874370,264311606799826946,217603246775141173,144403273359557121,144399983244609024,144400137731311104,2594075588734293248,73749832627519775,72907563217584130,144400276311638018,1513211678168519936,33620777]

def w5_10 := unpackStates codebook 96 [2594075589506057990,72572320098681133,2594075589155749890,169451389133652333,3675008764224287488,23926691575497186,4755803247720012610,18240704562592940034,144430902531981569,14349594321318781952,3675501500018327815,231958470583927296,72903771667038721,564063475400706,1513211678165150997,437153728609453580,73748261021680129,564255675187202,73786026350427428,3674939787034492930,564234500980994,564066561430817,144436245504791332,72907563234361358,72907563251138562,72907563267915778,72953703782809602,564062435213314,433213078935510820,603636782596609,361659086961836595,363352334866186499,363353434377814275,362128578424471811,432770323608371459,2594075589438931711,73759728232169731,564255675187202,785040307149407780,252208176236135173,72941601420286981,564063290851330,4757490064970613525,5266115347886572777,72960383278776579,144399970044542978,1513211678167733504,366198953307472336,144446295694770481,226305889883923456,4683745850998915674,564986625868032,4755831176790606131,158470421585330635,2594075589206081576,144444096671515005,2594075588709852160,216728125683466753,144400202457940481,1513211678169437440,870602111572969153,73765225790308614,564255675187202,73786026350427428,3674939787034492930,18298291552912079]

def w5_11 := unpackStates codebook 96 [724586769629702,1379227394494367253,3942853596152321,564062434084614,16574935487190795029,16646993081228526858,16719050675266454794,10017694429739156746,222083765231617286,362130777447727366,73749832627519747,72907544661983234,432347768068243458,3674939881555296663,3108609652489737473,144400202457940481,1513211678169437440,437153728609453580,144449452847923713,86412827950457856,18088168043162239061,144417708392448259,16791108320860644352,17655799397759517962,1513211678165157377,226305889882189317,1945892590184301065,73749832627536384,72904081475502082,564063576064002,226305889885041941,17804136711576361729,141886478039974657,72947189139243267,144399969222459394,564056427926784,84763550442139940,131488396580356123,144398673701241345,13124615222673024000,1953721266502500609,3675008764224287488,4755803114576026369,4755803179000529371,7003941856283328514,1959910273392508930,2882922787138306088,2594075588716930048,73170454424191263,2594075589407408130,216910644613677569,144400202457940481,1513211678169437440,437153728609453580,72501990361399809,1513211678217732098,89267150069510147,564057352699906,9233505144623174692,1945843265689485570,163256740622778880,16070555411153040128,144417708392448259,9297118540916139008,1513211678165224707,226305889882251525,513]

def w5_12 := unpackStates codebook 96 [564075285414150,564062432341510,3824963467128031509,79984063557009667,146651916024217602,1513211678970364160,11751298811300086224,128094204181152513,85855455649333507,2594075589440962562,86413097023179036,2594075590514704386,649402353723703734,9598053992940765186,135727014958072321,3674939502913323010,4755831176785203457,109003385335840770,138823238638322176,15866744609015267330,564057335922689,284892258883411748,564234752623105,3675501500019247395,564062382003456,4833769783659018261,73759728232169731,564075521441794,442478672002751509,144449452847923713,7504122887716807680,101652050101666305,564057369477122,3675008764224276004,2594095414839869953,18298291552928769,2594075588748576277,1009370520614994195,144399983245395456,144400189246539264,564062382986496,14993890543006853397,128094204181152513,84729555742490883,2594075589155749890,649402353723703734,144636575635013634,129269582530687744,73749832627536384,3942853094211586,1513211678537876486,4185251437317568308,194522298684867011,219456014028768780,73751808647889409,564062546695424,1513211678165474837,5194057753848644594,3099191316383400217,80786290785649153,144399990059761666,564062549382400,1513211678165362709,9949086124]

def w5_13 := unpackStates codebook 96 [5909286773488092166,2594075589206081617,144424305462214955,564062461236480,1513211678165820949,2599984368483240935,6773698767695797004,288004976307942144,2594075590783139842,144424305462214955,2594075588727809024,195085248638323974,11457685307806318891,144400116206403841,480219400052486912,219543974958989571,649370103132979713,16795330393958187010,3551392870936150788,564569760072193,3252724839475182372,144398669406274049,226305889883923456,4755830898467799561,22920429089849788,11261417135169843,2243918522944166180,564234752623105,199356852134347044,564062461891840,1513211678165826325,16867387987992970925,126686829297599236,144529858578481457,22920427999536128,1513211678165826581,18380597462789458941,900743015251903243,219692409028739331,72905906265784833,9373398209138787009,901587440182035212,3099212207104327939,84164196664607233,144400015494021122,564062560589056,1513211678165479445,226305889885291212,564234752623105,1513211678165479701,6125233043333055279,115162854486852096,564183213015553,1811572958716619300,129480693209104897,564182652949760,1513211678165865493,9949858960351890581,255320893654369027,217237199563915523,72915857705009665,144400015661793282,564062561244416,3674939881555135253,564183213036801,1513211678634992917,4683745815811719622,18295882227328000,1769779]

def w5_14 := unpackStates codebook 96 [564062379705350,72909380894427473,622376011497474,2102376183504122148,162692652522995714,131488397113045760,144398673701241345,13124615222673024000,111749018907967745,17019947533217234946,4683745850998915585,125047457880027904,129269582108770816,4756233662465458688,3674939912425046659,158470559024293915,564057990234152,2243918522944166180,144401010163450369,82190701809050624,189435739170157314,564062953931265,1513211678165868821,11751298811300088994,910876114413486860,218058534749864195,72915922129519105,144450547562643458,15214285449774048256,1945839967154602241,635517749969408,1513211678165870101,12111586781489728679,141886478039974668,1945839967154602285,635517750952448,1513211678165870869,84763550442139945,4683745850615398402,4683815080754754304,144516664439812704,2594075588712342528,9598015510029666563,565020983296513,1945892589127457331,4756233662465458688,144657467966554206,134037065166893824,2594075588714374144,73170454424191263,2522017995369480194,14357427734450185,219737489005602354,72915947899322881,144400016014114818,564169754547456,3675008764224275236,564268508512730,33627940]

def w5_15 := unpackStates codebook 96 [564169751593990,649402353723731236,144543117146652674,128094204181164800,144427603997098285,2594075588712342528,86413097023179011,866121593120751643,691811857302273,175414985617830195,3905465310583796480,3674939511637475355,7998855987224706562,622334539202562,108125973509372467,72514045982409188,17520128460934283266,650460238494957836,3540955215630106626,4755830898467799561,22920429089849788,144602490770601538,175414985624990464,497405866937561856,144410905768100353,2594075588799505408,16799552859736768889,75704828726214918,564105134211074,17808358835136795940,75708127261098252,564105184542722,4755804303191631908,564105201319938,18168646805326986020,75713624819237132,564057973456898,1235112206413523748,4755894670142210650,144410948717871618,2594075588901676032,209738440101659319,144400726695608833,2594075588910130176,973380051917671809,169449753354961409,121073823830323968,1945892590184301065,2594498144746226176,2102376183504111355,3674939502376452123,1945892590184301065,133773181734109696,635517750952448,3674940058705691217,4755845303788110453,11611405911103569954,75860959377359106,2]

def w5_16 := unpackStates codebook 96 [564107514545158,18168646805327021348,72571220587053318,162692543992168475,2594075588910523392,975068901777935751,144411545718227457,4755830897642841088,9954081086092870107,146679403810783501,109550254440857856,3674939503047540738,139049957050155482,7672392166425088,108738402812625474,3675042033006904130,11261417135145453,75869755470371890,564107650793474,3675008764224302372,144645371723907461,123325622251500288,1945892590184301065,115408189310255616,10318591287226086153,571407599665667,166970736316249907,567314495852882,563850453478527539,3674939514875478018,145421626933117359,112927541208888064,3674966990167146523,1946096217790022380,18295882154259200,335855722342898227,162692903124271106,15867025920878129920,543198254465543,466476398186818,22824771578239810,17240343982744111441,13997750599408549889,17456515112541224962,26812698897481730,13637181425827546690,4684168303154446593,17668504526799307198,578301022175757,109549841067931443,2207113216002]

def w5_17 := unpackStates codebook 96 [564985818579974,18375024029775420723,17240342360039227399,612843593496920078,613406542162706944,5837097573036016128,13925693034361651586,17456515117742161922,13565405042965610510,17600630357928050689,17744745546037461006,17816803083804606478,17888860677574098958,162692573134192654,17028401455659372903,5838004670276981000,5841622063677657454,411042565015540126,685480630091874641,9750585140723680593,5838275150284607753,1284177980722057669,9390306327403792721,4214711698936065,707269445483074,4755904844064654914,4755802869762885772,4755802972842099659,4755810635063756166,6864048853306461207,639302239956386304,16011141109056549632,565068227936775,210880832683368243,3674966994462113819,1946275438185349819,7003941854213387008,357247822120222722,3674966990855012354,146336420607428579,109003383795692288,14569989335482118912,452278091776515,31836578231840563,4755845470436508738,574750813]

def w5_18 := unpackStates codebook 96 [11260906084566022,129253090074417971,14141953126683574312,4755890740066910212,4755819886423312624,3602899030356529407,1127080933745230300,2887426386868974336,976476277303948032,144411567193063937,2594075588911113216,132051346529519357,144452739236102665,10386426649245463296,75876352540147981,564107751456770,18168646805327024932,4755803688996110593,144411592962867843,2594075588911506432,143310345597947286,144411605847769601,2594075588911703040,115162847926881689,9894689866006928129,2594075588911834113,2594144853654832278,335855722342616863,18295882230464514,4755831176790606131,261280253242048514,72596509356982835,9368051281159258114,2594075588809794561,107281548578983323,171474337491189762,2594075588809991168,981261351265570205,144411640207507969,2594075588912227328,660661352792130548,7601142930407426,7003942250325475906,13196672979937984514,144505669322670337,14061363945165890560,75893944726192385,564108019892226,11755520935950721572,72823008749814029,564064717897730,442478672007941412,4778884358767379025,564056178294879,659926020102978,17520128458985293604,74249075331039492,425516689784834]

def w5_19 := unpackStates codebook 96 [2594076088292672518,3675510296112136794,338106491362947584,16587359139639865856,26742201570820099,3698918745322939699,4013217471545856,3675442190818155315,14718326604325597952,3693514716560359440,4755819684559868242,4755819688854815404,4755803183295500496,4756225679228408017,4755804248447389906,4755819706034685343,4755819723214557396,2594129538623475949,2896661338974073627,12471874811823137536,913690864180593420,219742986563617027,72915969374159361,144427457583579138,18295882227328000,144657466351812915,1513211678145455104,12832162721869008049,915098239064146700,219748484121755907,84726850265285121,4755830897664851970,18168646807511498754,219749583633383681,72915999438930433,144400016215441410,564062383052032,1513211678634993173,12976277909944863932,76882251094241537,2594075589440962562,5836667599565029635,564056228626818,917912989032644900,219759479238033667,72909389484261889,85911530746478594,2594075588971200514,119103497600827814,144398665111306753,2027745740833235968,564518220464641,662873578875257636,23926691579625474,9390286707741432642,80822901405790977,564057537249282,11107002589609300772,144444096671514881,0]

def w5_20 := unpackStates codebook 96 [564056850695174,14427793123311908,11535126081816251458,72941601420284162,564056346066946,142449428194787620,115162854486835459,564183213015553,2594075589203889173,483597099766710762,219764976796172547,72916059568472577,144409864038580226,9458122176038380544,5990913414865813505,72916068158407169,144400016483876866,564062564455680,1513211678165879317,118540547647409219,144398540557255169,2594075588714112000,72615201052164401,2594075589440962562,146651916020089116,4755830898467815680,8445093732746919938,2243918686172938242,564234752623105,144436245504807716,13264508284758523955,898491215438217990,564123083473409,77445201047651108,4755816608275103746,144399990462414932,564062564717824,1513211678165880341,226305889882866407,121880868837917185,564062564848896,1513211678165880853,13408623474172431569,255602368631079686,216644562796545548,3674939062273180161,144398381643465304,564062463268096,2594075915151658517,218080524982419743,72916197007426049,26459762339414018,144534256625017139,5049942565775418368,219812255796166937,72916239957099009,564077316603906,2594076061985693506,490352499207811073,434262103189225734,73753934673478145,144403289399951362,564500498552064,3675008764224276004,144424202735190529,3468897623103841280,144398450362942063,0]

def w5_21 := unpackStates codebook 96 [2594075590362137606,89267150069498366,16943667708530196482,73101185191641346,564057352699906,9233505144623174692,144511166880809218,564501040611584,442478671995983652,144601391258796463,146704537998734080,4755894670142226688,108738401490042907,564853479595842,145208321677356851,10592787381641949952,564806234931715,34412514973712947,1513211678215819797,15282120919158752979,118524054972990982,144403414741287229,564075349480704,1513211678215695893,2243918523548238477,564157443211813,492604299021452836,435989435956461830,73753964738249217,144403289517391874,564075311404288,163258791470891073,86412826927047680,3905465311074385922,158470422008102914,15642408891835351074,493730198928295430,434275297328759046,72909561282953729,144403289601277954,564075311469824,16002696859549172004,123027654600361478,144403414741287229,564075350136064,1513211678215823381,10526319712655509217,130908953948259844,434282993910153478,73754016277856769,144403289718718466,564075311600896,2594075590361650197,434286292445036806,100206874472743425,1513211678217732098,117133172763865137,144405017367937537,18312761993408553984,144463887880814849,82190701806625792,4755872684204622404,73100451104424693,1513211678217732098,10742492494769293034,209440472450532868,3459322056410267910,513]

def w5_22 := unpackStates codebook 96 [564478995006470,1806248015330084388,603963200111105,144449594229676851,2594075588732527616,100244674161213856,564058023788546,10674657025381750308,72761436098658561,4683745817530728450,15502515825929692160,121322466651013377,662873580256821250,23926691579625474,17388704934718872386,4755802869762904321,158470422444310623,566038054043688,10593085348655509555,118805531967225858,144403414741287216,564075350988032,1513211678215826709,17227675958182807278,499922648415929862,433109815003316486,73749644001149441,144403275994955778,564075351315712,1513211678215827989,12039529187451995891,73786026350424065,144403289987153922,564075351577856,1513211678215829013,15138005731082897143,73786026350424065,144403290054262786,564075351840000,1513211678215830037,2594075588811424174,85617961137733894,2594075589709398018,113755473043325398,9233505145713597185,1945843265689485570,163256740622778880,189455750161117952,73786026350413727,72501804571885570,1513211678217732098,4405646344085045716,144398398823334401,2023523616180020224,85607975372260504,2594075589709398018,7576180752317022568,144452739236102665,2594075588714505216,86413097023179014,82190779252146178,3602951179597775428,144464201765618663,8613602304]

def w5_23 := unpackStates codebook 96 [1513211678222517254,2594075588811686326,542405668850761990,144398549147189761,1811572958722991104,144398600686797313,2594075588729250816,17603766100913357709,565025278263812,163311561618924339,2680486211834557184,3674939514288275458,144590396142519547,6571596289918776064,4755803976794046466,144411670272279989,2594075588912686080,26812690588566201,12187866500179011620,75903840330842381,564108187664386,18295882093401380,18295882227423268,75907138865725747,564801891991554,573064601557555,4755810552372199489,108738401490042907,2594117375276113730,210019915078372782,144411708926984705,2594075588913341440,546945462201028018,144400730990576129,2594075588811039744,331335630040665523,144398450362941953,2594075588750091264,987453800753203097,564479565758977,13484903192861062180,74197398284534029,564058023788546,10026138679040776996,23926691575519745,13629018380937575460,75925830563397901,564108506431490,3675008764224290084,9458122177128700673,177103837042180097,210301390692692736,144411781941428737,2594075588914390016,267159335350635970,144411794826330625,4683745815911277568,3674939619542443008,158470421585337089,564108623872034,11395232965761812260,131335]

def w5_24 := unpackStates codebook 96 [7600930661008390,144405043137741378,2594075588914848768,635518173905536,7504122887713704228,144452739236102665,11539348210493440256,146764066206122247,2594075589539283200,3675008764224274903,144405051727675905,2594075588914979840,993927725217548194,652036769055233,121371790089167667,3674939514892255234,568070410083101,162692903124271169,15867025920878129920,4683745850998915591,16299371484999398144,564986623558145,18375024029775420723,612843593496920071,613406542162706944,2397218818179584,793031351648578,488466630808642,504959305112386,5859748547654092098,5838270753791870146,5837097573193961728,181061019220640130,26531215721251328,1067909258511170,3675042033006910274,146330923049288173,177103835483943680,1959910271489815296,2882922787138306088,134037064645624320,2594075588811760640,995616575077812132,144405090382381569,2594075588812284928,553137911688659598,144411880725676545,2594075588815102976,334994804737904090,7674716319908353,2594075591821081124,144905955979707482,35992320]

def w5_25 := unpackStates codebook 96 [564806889440262,10979942158457651,163265536715752514,3602951179597791488,1455225649780359275,3602883993409896704,163257557270397320,3674939557285012480,148201192328136674,10318591180070073088,4755831186230608398,6864048788965818370,10390648773912965888,578979627008526,1050802163187633971,3674939557607047170,3675369413701293349,148240774746738343,13272952535440896768,564806234931726,6150565791232080435,6139251150855615232,2828823527002603585,426893987430912,4684266099536108339,11908080401412928256,11691907653998608399,4702321032386707472,204141926161859072,1201126293671199232,1201407768411718144,1203096624824795648,1203378093255115264,1203941043439157760,1206755793206723072,1214074142603100672,34412514973729280,779837212303426,4751273212041794,4758969793963842,4933792141866562,4971175538167362,2378004176389122626,4467530496283187,6360248297906659620,1955688310021226498,11330476518156353,213402231857773107,15354178590520124160,550323161921553921,73748626093900289,564082283642882]

def w5_26 := unpackStates codebook 96 [564075352163334,1513211678215831317,11030722870921003517,2666452036832265729,10814550247740735490,1513280943085913604,79134050907925279,2594075589491294210,89267150069498251,564058040565762,442478671995983652,144646257091019265,4914271627025527552,3674939502393229314,3674939886655242789,751249909728258,2828823950841102658,181342452794540544,137945828374692352,154531016344731910,135412554196464384,144403414741287216,564075360687360,1513211678215864597,18295882093298839,2594075589489038101,9373485340033155334,541299469992396295,434461114793853190,85570154208952833,1513211678217732098,442478671997502429,73754716357526017,144403318575529986,2594075588792489216,79141838203650561,2594075589977833474,72597608866119984,564058023788546,73786026350427428,564056882937858,180763010179268900,3674939502074462210,4755804042288972034,7372710698575560192,564056831589953,18295950829249301,144403367848841778,2594075588709590016,73060503261413651,2594075589172527106,154585837340975105,159370911947698944,1599622301314855680,604950442868738,4294692447715891,12700713930310293314,5702067574407172,10050]

def w5_27 := unpackStates codebook 96 [547565398983686,4755805502577839682,9642718389207061,4683747723856345922,4490406935307112704,5845198468327482193,4224474023940363,10166031742465590036,189737224080786951,10665088121697337606,195929815273046018,4683860444166685185,4224474004730368,2090669773370822435,203508612084007425,73754750717280512,144403292587622402,564655161152768,6562628664461211699,2594088787741245442,123901856506053211,25897901779583489,1027383992518718274,3942853041067264,2594075589002502165,78923034836992513,2594075589004754946,4013217520484865,2594075589002526229,95487177509437953,4755857290205331458,77407637582381489,1513224876568346626,2594075588761289108,13331219101100671251,180167075078209540,1009370520614994195,4683745816109126912,1166995313605551104,333944861294998016,564131673408001,4013218716582180,77407641877367858,1513224876568346626,12620212064406187526,73356271889285383,564056127963138,74221588043530803,3674939577923272706,4755808912530211329,2594144855034822670,128673646808991666,144398373053530625,2594075588710179840,72762535610286360,564057151373314,8607035940]

def w5_28 := unpackStates codebook 96 [564082835325958,10386426649230427684,72541533773103361,564066529837058,18024531617250789412,72542633284731139,561582160994239014,144405236411269633,2594075588714570752,562426585920112589,564406551314945,18096589211288510500,74255672400806147,564069348409346,11683463341913133092,73147364680007940,564801405452290,573064601557555,1964132752579297345,158470761156329984,564064768229416,18240704399364324388,74257871424061699,564083088949250,12620212064406197540,6845784949036810753,658651505671939072,1022880134924865026,2594088787149202432,129572166823585281,340051677724688896,5910695454014587392,2456592444601410,4755802882647809858,4755810811157416123,4755806391636067509,13709520253204168796,192601452697485320,630576515746054656,630857990606176768,340094339780854272,2466488053940736,5859761741793376578,199356851425657344,281547544625234432,14430096504003444992,12772771530912432136,14646268975915335681,13709520253455826952,640991091721633796,4755890629086691584,4755805176160323814,5223787529197]

def w5_29 := unpackStates codebook 96 [1272143560442886,4755893848948068674,4755819821998803176,4755806434585740713,4755807435313123567,4755802891237722345,4755811013020879082,3674947119631829229,3675020889738448402,3944932612000875,1321827729936435,199058883862505523,109831317607284812,18296020793494272,5710846202152689217,13478994559090606130,2886300486958527235,112613081704506112,4900237452008031398,163256619442176002,564805397320960,1445665461897921075,2594129470189278464,154569344867762895,1009371122514264524,153967337107956736,4755857561624773808,192531998777016780,1027383884080427776,17668465770824676096,34441321271968770,34412514973725491,14714104431708908595,3675071497338124801,17112045809335009988,150026490801750019,2916699938390291265,144399983245460992,144399983245526528,144399983245592064,144399983245657600,144399983245723136,144399983245788672,144400137714009600,2594075589153723648,86413097023179011,2594075592663171074,137664353389314517,73749832627519747,72907563519574018,72907563536351234,72907528086093826,1513211678637162498,433213078935503672,217592195891331585,217592200186298881,217592204481266177,217592208776233473,231093919507546625,144446162902974977,162692652519859200,143028870629769728,513]

def w5_30 := unpackStates codebook 96 [144399972845138438,432347767646655744,432347767596452599,1513211678165370510,790388331706910211,127514761553314565,231114045657252681,1945839834362806785,2594505841327620608,80822900768178585,564075286560770,564062434556166,564062434266886,564062434556422,564062434556678,564062434556934,564062434557190,564062378014982,13985084226475870485,2247037828858970881,144400189573038593,1513211678167733504,366198953307472291,74000585703162161,564061966434306,79978475838057764,566862721318914,86413097023179059,110708726327017499,18240704562592964673,72507448912642305,2594075589206081538,144424305462214955,4041136459711849472,72975776441565443,564075437555714,222083765231816981,144449594229653785,442478671999869952,637721643057665,708368960389683,82190701806624533,1513252365195543077,1513280943169863961,256744761212343046,3942853596152321,564062434025990,222083765231544868,363382021680136454,363383121191764227,363524958191747331,361321536889684227,73749832627519747,72907565935493122,72907565952270338,72907565969047554,72907565985824770,76848181266481154,2594075588736319490,72963681814446593,564075286560770,564062434592006,564062434592262,564062434592518,564062434592774,564062434135558,564075286560833,72907566069710913,85855373491568642,2594075589440962562,5836667599565029635,386]

def w5_31 := unpackStates codebook 96 [144399968902438662,1513211678168716544,3459632028528477708,564075838833153,564062434593286,564062434593542,564062434593798,564062434594054,564062434594310,564062434594566,1513211678169844486,10021916554389817004,231114045657252611,144400138033431041,2594075589506045184,144446295694770553,7864410857904284672,572859046953473,162692652522995777,11261417160331520,84200600488714020,1513265558498574338,12976277909944861177,1240764787118375681,564062953931265,235054695532593444,144400477335847425,1513211678216164608,3459632028528477713,564312062034433,4900237452008031780,438256817948262402,1009370520614994195,144399983123957248,564062393996544,10377982399928992533,10450039993966724363,10522097588004652299,15638186764697535755,222083765231617283,363545848912675078,363546948424302851,362135175494238467,73749832627519747,72907544729092098,564255675187202,564062434596102,564062433944070,231958470587391780,144403312014262785,1513211678216492288,441094378283402755,144417579895620097,2594075588743406592,362137374518280705,73749832627519747,2090520156534341634,10697367674224642,2450577223426507330,4504849463849472,18295882093298453,363549147448738083,363550246959186179,363551346470813955,362138474029121795,11026501016836243715,3748683748439426315,5266115347886573217,216672050587238659,144400189573038593,564062462350592,8606918933]

def w5_32 := unpackStates codebook 96 [2594075589506053126,84763550442127790,564079465070594,5837549124454521892,146704877751500802,564621551354112,488466632343859,9390288387325297218,9385902124871270657,2594117375282397441,80822900768178585,2594075589407408130,144436245504786871,144399968903692339,1513211678168716544,484160049720132419,73759728232169731,564075521441794,2594075588712399637,144463887880814896,82190701806625792,4755872684204622404,73748175122335962,564056831557634,18168646805327382037,1009370520614994179,144399983121204736,432347767646655744,432347767596452762,432347767596452763,4683745815834199700,144399983121270272,432347767646655744,432347767596452764,4683745815834199701,144399983121335808,432347767646655744,432347767596452765,1513211678165370518,351287368038286851,432417032516993797,1513211678165369547,837113177840879107,837394652817588997,837676127794299653,11689662379896931077,236743545191465734,72903952055665153,564063240519682,366198953307482389,74002784726417713,2594075589440962562,285982029491863836,18295882230464514,3674939778427191603,564183213025282,3108609651399322148,144398600686797313,4041136459711849472,216911744122093827,144400249702580737,564062462743808,1230890081762806805,126948603225833734,564256227459585,73786026350427428,2]

def w5_33 := unpackStates codebook 96 [3674939787032345094,1513212521035612418,14056860345537266074,77412305859641601,564066596945922,182683857189994788,845275952165492741,188031881546105605,352694742921844742,476825207651244038,17439626615645653507,82190701807796995,5189836128504514306,1731094196632289561,72907413547647489,5837511380348965378,6476128386549506,79117559564207938,1297321620913784578,3104387952054304807,144424241038033409,564152646303751,6476127833022470,5261893245801075266,3536733090976301750,144417708392448280,222083786723107840,1657888866956345624,4755821281184924160,144399990260105223,144399982693580807,144529711509667858,6476127834275847,254741452359075650,201542680512168195,482173232292692227,229408703206523139,80806408103264769,504967315457050370,432347767948842240,432353269415871370,432353269415871371,432353269415871432,432353269415870918,432353269415872178,222083786723110197,11248585748418527512,1657943688040546305,545641239757312,4755821281180490818,14773495658807558822,17799914607326855938,17871972201364783873,2956050235513701121,5965950209884444,658651454111220501,82190784232687362,19494389764069122,518758413249811010,144399969372471397,144516516850040839,504967779012902919,522980605546275840,504967220645266944,144400016700933632,564062565307648,2594075589505889813,219786967028728067,72916141172851201,2]

def w5_34 := unpackStates codebook 96 [564062565500166,1513211678165883413,15858581671461981403,128374579646235404,649376940704139523,1513219383313568768,1228379986927354748,7422496248862016001,1297357750118848548,8008526363909881870,113999148331566850,564153148244481,5139117734232356,72560281657542466,564056144740354,1739515364678868516,144398630751568385,4990551435897807872,4755809186553676288,504967237394038902,2594075589094216960,144436245504787073,7928378237082796055,330193239409819729,72875720883437848,78815171379726082,1513217179986952194,1230890103254091499,2615491056216703235,72503051252007174,260108175857156098,13192450695602774865,209721947511193858,73097822232576513,144398510240827138,504967237712805895,2594075589089236224,2042892631415553,4755877356274909747,4755802977137066480,522980518107676690,1972528199308544,2594075589086401301,72572255674499585,144400082198857474,2594075588745896983,504976158442520856,1657888862662636032,4990563779605497681,3674945275984757248,144543366602836999,4755826503879753735,504967215080341511,1657888718964593920,17808384123904236324,150959802578043395,158470420508062464,5910765604020813847,128673648759406673,140801]

def w5_35 := unpackStates codebook 96 [564057132434694,144405133332168273,2594075588812940288,26812690588565902,74228184610139955,564056262180866,11395232965761414948,74230383633367300,564082635964418,13484903192861325860,649563037006692615,564268512641026,1739515364679072804,573064601534895,162692652522995777,6864050441282408807,8012748170641224448,13629018544165552130,74236980703133959,564060221603842,11467290559799344932,74239179726389508,564082770182146,14565767103430246948,74242478261272833,564082820513794,1379252683256477988,504967959961010689,2594081090614600704,115997596648079645,14273879962041139712,2594075516778467588,144406713276498522,1657942588527096599,4990563779605497681,3674945275984757248,1531786884496238343,3602917368765694464,1527283243952504944,3602884010589765888,2594075065536479617,2042892990415237,15718688629528322596,189996863410602497,3681413431169324802,1657891539286884908,1307788915708706355,17164062682192884480,5069372229947905,119401465520504883,3674957099763433490,337582174608949733,6503830322102784,4755806172592751938,496]

def w5_36 := unpackStates codebook 96 [453114771735814,4755804119598371394,2416738389131271,618966571313792834,505410529960346112,11259562314761515776,133756689152344065,14642046844683683992,3674945275984124161,5862586387165130242,5868561203435950412,200499245226021213,122249665549872721,12700726342989209681,12844829154612477967,12988944342721888271,13133059530831298575,13277174718940708879,13421289907050119183,13565405095159529487,13709520283268939791,13853635471378350095,10538986145667219471,14069808253542465538,4990551404797100047,618191617990218066,1136668523989647872,258466596652532224,1137231473822482944,1137512948704690688,1137794423681466880,1138357373850305024,203860451171058176,1138920323631694336,1139201798577865216,1139483273555886592,337561065108881920,139684156291695104,618754566604472832,1140046223589720576,1140327698566496768,5913861828602577408,4455504588926545,5865665019722769986,82]

def w5_37 := unpackStates codebook 96 [342844226821883142,684917717355032145,686325094520258641,9390288387325921105,1140890648520049153,1141453598594843136,1142016548548395520,1206192843017110016,5865728950336373248,4755810965776257398,4755810974366173409,4755806425995806947,5927300567486433508,505110365136503419,614515949396705792,3674945029160501255,1297581169982245001,5139117740274432,5068491761649474,203281008395856691,3674957108605026322,1657750392916084096,3674945275984757248,505718393216828098,10750936765606736640,5072619225223683,115742290639098163,2042892910723095,510933158125040179,4755890594459242828,1311392244073433870,4755807332233905101,4755805399498621903,7296394626573796011,429093005246976,5494954715496078402,426893980353024,16952112038677606466,9746352550046728195,11980137969567793153,12052195564713017349,11331568736010245,9602237502643526978,12556598723263725570,518758393171804165,2208]

def w5_38 := unpackStates codebook 96 [2434348825642246,2439000258815810,1576983142439234,4755912540646060866,5494954515566297183,635361590269067776,192882926893679104,26249740626772480,1604470933138754,1215463925097652019,192865334911250944,2594081090668733440,567774610561565165,6476540703409922,8440871632771224130,522980585145112322,2748321818939499520,11334981938849810,9642717646789683,2594111052231214899,11335084416702210,116023766068359219,518758554181763112,2522018733634027560,11278940602958300,11266850771968563,9626353156305675,1972528272446799,1513217179984712981,18236482296205083132,115146355336413441,78847168534217217,564069314854914,19494341546475812,16867388010558132802,541862420029767937,144534192200811009,2042892910723095,82190701807807253,1315614338605651714,144505604898505216,6476128203374610,144399558212847426,144417560754192391,1513211678523921664,18380597462790832619,5838377056710236161,144398626456602370,2594075588709721088,78852575931203989,564060221603842,82190701806340644,1311392424413759234,10238089654434988046,10742492494783840513,1009425341614522625,565028735948032,3342899]

def w5_39 := unpackStates codebook 96 [780661864006918,4755826503877496853,95443106970861586,622702142426642,2738493138515527956,14380521773609746,12394915745244595507,505788018917378,268020253156627507,518758601426403379,14718326543680143411,1306888328750170113,514574740572274739,2531867742786224179,3694361358545104144,432389763855810600,432353269415870953,432353269415871135,2594075589086478841,216652194953757185,504967362349498648,1972528444081664,82190701807797013,1315614338605651714,504967297925333504,144399972862132238,144399990411100167,144399968432947207,2042892910723095,2594075589087085318,78816382208639489,4755826503879753730,2042892910723141,1513217179985410054,72925108829815057,522980585145112322,1513217179985843456,23716466046468609,1972528205719302,1972528205969926,564075436357126,442478671999009557,72903861609693697,522980585145112322,144417579570824704,10997319654639104,1513217179986249222,467255058443081734,78852575931203982,432353269418033154,7211670408402114828,78880153882722584,1513217179986952194,10242311461154179334,72503050866131201,2594075589088641026,4755877356274909697,33286615141056530,144399416227374342,10161809639306503168,9225060916813437186,2594075588713645569,218103550302421505,432826076579168769,433632018602328577,432856862904746497,459265]

def w5_40 := unpackStates codebook 96 [1513211678520520966,144436245504792676,564152646303751,13004431996196356388,73769533759947011,1731076144867837698,89230939267269121,1519685602682083074,1742916145654137113,1972528759177729,2594075588709713429,1657888862661378328,4755877356278712145,5478403546934280210,504967233528006144,504967233528071680,504967233530889728,504967214511490560,432353269416072448,438256568836909340,101732339130237441,504967233852671746,504967240060438016,1513229274618991872,2042892990415129,6567374186713795861,112030034675369730,564153148244481,14497110290367381796,72495354284736769,564056262180866,144436245504792612,5139118510178327,16867388487299499842,82190701806387458,144405008526345986,504967223619944455,564131096696064,285438716246360356,78923034836533761,1513217179986952194,18308539890243011508,548054869517402369,432779961515311617,72495462012617217,2594075589088641026,4755877356274909697,5478403546934280210,1972528204158208,1513217179984835861,10670434922222649814,180167074956574977,144511102456627713,549462244638982151,144512201968255489,504967215633989639,1972528283194624,14493709530888734229,72495354284736769,564056262180866,180465042523756580,144398630751568385,2594081090564989952,80259950898709668,2594081092049049346,2594096689858413065,2738509630954144133,5151095193618]

def w5_41 := unpackStates codebook 96 [3674945357605110534,3674945275983666203,5836690689307749890,19494341203608075,1009635142702146,830414747374914,796329886544962,1047018537847362,1318597909793858,453282258612290,4755804119598371394,5867716445392163335,33286615063806464,4755816883136434739,9746352634884784516,7279843398335463425,1101994123870720,3602982239945720130,11334874564657837,74214926048560947,144405094425691906,1657888723311067143,3674945275984757248,74218224580919559,4900199579305117442,637721443106818,4900229845591589427,1513232650592327426,4910049523839525377,1315614338605651714,26185088459293184,14926055095111183908,10521012516040409602,1972539213742082,2748321702701281316,506807799389372690,185266610860667648,8809604101423956007,3674940409845789440,10593513277692642035,518758661555945474,10611043684206116929,15438902485284159490,199638328306434050,4688848645002772992,4685753661457380096,1451039790524992256,2900675510247883437,2235474437925708800,2666435544241799430,10985229867026178,1972528255983878,1972528255963910,1972528255965702]

def w5_42 := unpackStates codebook 96 [1972528574881030,1513217179984997126,99929256024801793,144403367597183490,504967214375698439,504967289687261440,1972528214971648,77968598647250197,154569344750322656,2594081091277291527,145428159578702390,3602887407439183879,2594081091176628231,508681358126728194,3675008764309091072,4755819082157436935,140247106827976724,1099795096551936,2468535907637007682,1052516103700992,5846042868628652097,2184537921361760574,5965956791733073,454025734622478868,1731123909098602776,159316039761396225,144419753031774976,1370784923387956743,156501268519453185,78922970411708928,1375005270660350508,1369655063420742657,432779897090485249,111752188593832216,504967362349498648,2594081090558825728,14489487655312819970,144435145993164801,564174045189376,72502982146654499,564131473457154,15646631013998961956,144428703508726017,3184889370691838976,6571596290762932226,18295882448568322,4224542717388339,4755809186552775234,192038502156861547,4755844370925896192,9530179822706229638,33286615375937537,5846042852835992130,62]

def w5_43 := unpackStates codebook 75 [125537848221238790,5838279549750682449,153978907728236830,2450522257510170639,144398630499926272,72541469352722446,144401031386629890,156501193962881031,132879278869197568,1972742903704577,3184889371547489045,522980584074706946,287688407114723840,145381830370001409,10462706367947617024,3674939873770340867,1267746352398892,1315614338605651778,1561589979759104,3603015225294629186,23646286063665170,1015336316163981859,23716465871700480,4755816883137234227,4755816677831082989,428840455242705,5494954715496078402,476372003602944,5860398428835575362,325739115882234368,431292031451648,33269024813057587,3960591215186995,792649146628310819,144423072807865379,3693309044329939051,12684145360469439232,3689292739883761668,122]

def w6_0 := unpackStates codebook 96 [144399983130031111,72907533868926720,217584596752465922,361420183815848449,72907611015610627,361424551797589762,290965991146520835,700598913647837957,13764970794688120068,5836667320441046021,72907533931644416,5836667320441047062,564062436857344,144400137749659729,144427471473758464,572859315409152,22799481724665937,138840982480333137,3747011666119819266,3675026356409795029,72904119827828737,73749901352173570,5630818094481410,564062433965590,504967220700774481,290968190171038208,701161863601259269,13548798012574336260,504405361634378761,564062434101693,144399983130033671,72907533869582080,217584596920238082,361424594747261441,290976986262798595,703413663414944517,9729745528564155652,1585269272203298818,294422834246255927,3244039788554158901,7600937640133121,3746997653011956306,188910391336698364,73749901346996483,72907528103919618,504967220700774402,217584598069413376,6990150684113114369,361424607632183552,290980284797681923,704258088345076485,13837028388726048004,2666133182772216837,414620337309812227,294422834246255679,704539563321787141,14413489141029471492,504405361634378761,564062434101705,144399983130036743,72907533870368512,217584597121564674,362542914036826625,217652819254182147,72907534075167233,73749901536722946,72907532298223618,504967220700774402,72907533802669568,361424646286893314,290990180402331907,706791363135472389,14989949893332894980,504405361634378761,564062434101713,144399983130038791,72907533870892800,217588969196945410,513]

def w6_1 := unpackStates codebook 96 [144399983129640967,1585269272253506816,366480428284183866,415182187835556099,432452225462371588,6990150684113110468,72907533802866176,361424676351664386,290997876983726339,708761687972446981,15494353051598390532,504405361634378761,564062434101720,144399983130040583,72907550946821888,144399984254910466,564062434104832,15642690364325102373,366480428284183811,416026612765688067,432452225462371588,6990150684113110471,72907533871351552,217584579874521090,291004474059719169,710450537832710917,15926698615825958148,504405361634378761,564062434362077,3746997093341135894,72975845161042219,564075287609346,504410863453799702,564062434362006,3746997093341135894,72963750533136671,564075287609346,564062434013462,1585269272203311382,366480428284183883,275290223921987843,226587364858987546,217584649533587969,144399983431385601,217584597423554567,362542922626761217,217584649533260035,144398850063335937,226587364861621248,72907611015610630,362542617684084482,217658316812321027,72907534075167233,564058008059906,84218192674758452,564075287609346,1585269272203311382,16070813825393296133,504405361634378761,564062434101728,144399983130042631,72906597430265600,144399983197945858,564063138747904,370702552934855973,6989589172891353347,564056330338697,142467020179447604,73749901346996483,4827861158498402306,217582102986630914,72907761708433921,144399983936143362,144399983431405824,217327285748301831,504967221236204033,564062434104832,504410863453799702,564062434101730,144400275187550471,504405361634387200,564062434101731]

def w6_2 := unpackStates codebook 96 [564062491779079,3032611407687517221,217339363984474888,564183481451009,232257537750149940,504967221236204033,564062418769408,226587364859001125,289038611687866881,288963844896850179,217394434021654787,72906687966609921,72906425404620802,144400163586572290,3746997093341144320,73749901346996511,4827861158498402306,72907791773214466,72907532264669186,72907529378988034,144399984254910466,144399983092635136,564062438168064,1585269272203310870,294422834246255918,5270618947513942708,72953854928486659,2666133183245058050,10026420154017186462,208613639706444546,72960451998253315,564063040241666,16804056118236087589,144446364414247170,22799481722123264,4827947861017166644,533615326969857,9899193465902734162,3747038880157683969,115180440112923133,564183481451009,144453837690841908,144399974038569011,2666133182775567616,10098477748055114234,235072287517246210,72905103375335937,564075438604290,226587364859187493,144449662949130539,3746997093316375552,72619667818152253,3746997093394546690,190069276592431873,13493628918267314178,4827861159602291201,496988969763419,5908794531553389394,109302451576897637,181641519974076928,441111971091464960,603637051032065,144444096673940035,3746997093609645312,361045628191375873,360786143446434051,229464872671379715,513]

def w6_3 := unpackStates codebook 96 [564062437580807,433230671121555252,603637051032065,217662714861257283,374948859593359873,4185533251579937027,229426295308616453,1730232273888281089,6476128654983681,527484185040930130,1585274774024561920,82472198274614787,2812218914678178341,72907533872006912,217344869696733186,72907551255036417,144400163519463426,3746997093341144320,183562366779195882,73749901346996483,4827861158498402306,217583327052310274,72907766003401217,504967220700774402,72907533872072448,217588963962454018,72907534075167233,144399970062368770,2666133182776288512,3459649620714522124,564076107268609,3746997093693326614,577190858089497089,378889507941974789,217584649533260035,72904188547301889,564063291899906,226587364859003685,217662714858832134,144399983431385601,217584597557772295,361424757956018689,289859882448978179,433230671121548037,361420239650423297,73749901346996483,217584579941695490,144400249971016193,72907550929520384,144399983986475010,7600936851871232,144403273627992658,564062437250560,504967220700774481,72907533872269056,72906529925693442,1972528207953922,1585269272203247382,226587364858987784,217650620230926598,72907821837976065,144399984171024386,564062437447168,1585269272203308566,3829467066755401988,72947257858720003,564260004757506,79996068024102196,5836667354803863554,1968635998137041664,11261485854642688,2248422122571562292,564235021058561,142185546024878388,131331]

def w6_4 := unpackStates codebook 96 [564063289756167,875105711200355109,73765294509785350,564255676235778,73803618536471860,4827861291642388482,73748510398234882,564131172515842,376356233352970548,217662714858832131,72907740233597441,217644023166337026,78816313857802753,5908748008487649282,2060485097816133,73749836923733827,361424766545954562,577483328182157571,361438059385914117,73749901346996483,144399984036806658,1972528205862400,144399983130044935,72907533872465664,217584597658435586,362543897584337409,217584649533260035,144403273627992577,564062437578240,504410863453799702,564062434101741,144399983196608007,564122563646976,72959193606335796,108755993677135899,86694301433697076,72903892194561538,564063291899906,226587364859186213,144403483460763952,144399983093683712,564062438757888,5836667320441058326,564152594929152,417998037114290484,366480428284183812,715517087497453827,14845834705257039108,3746997094112887813,291026464286048515,1887578890436674309,72942700931908356,72906687966611202,144415376360734722,86694301433803776,144400202726379010,1585269272253506816,12111868256466437440,5122281634787427587,252225768422179589,378889507941974789,217640724626276611,72907714463793665,144400275188613122,564062409401600,2964775938300261669,370702892220416259,144415578088669489,3746997093318145024,131224513785430439,564243610993153,649419945909754932,139050025774809090,7689984352473600]

def w6_5 := unpackStates codebook 96 [564062434112007,3747038880151470689,72586682469318943,564056229675010,3113113251026672180,144398553710592513,3698018639195223040,4827874545896280576,72904188547304976,144399968904740866,3746997093579367680,1009370589334470915,2666133182776288512,4400338992881534476,564076107268609,4410149943712416549,564076107268609,4684380229735809332,3746997093609645312,361045628191375873,217642923649532163,252788719700935169,134850703133836037,381422782732370693,144400184925880593,4045639900425434112,73749901346996483,144399983936143362,72907766003421440,504967280830316546,3746997093693334784,5908798929601233409,144437345105608722,144400202474720775,504967233552121863,72907533872793344,217588964264443906,76848183749116417,3746997093344215042,144453837690831258,144399972864163854,1585269272253506816,1585269272203297709,366480428284183866,418560987067711747,3113113251026765060,361418848081019393,226587704144560387,9801803461887656198,5836667320441046020,5836667321195898112,72907533803587328,291975338531028994,1585555154621498117,6275203139394274346,362563959292756740,226587704144560387,294423173531828486,2666220039878804271,3747083950447726853,5836667668285227267,3747011666175348992,86694640719364383,69826776578]

def w6_6 := unpackStates codebook 96 [564063289757191,564075438604369,564075522490449,144398359617405009,10697175268872448,261297840188293714,603637051035458,22799483234615377,426962701451843,2244200076320729922,442760486258344198,86694640719364371,1027383734820670978,144399983089686016,144403273628012800,144399983431405824,433214178770157575,504426531477979649,564062434100689,17367850496584712997,504405361634378761,564062434100429,504405361986569494,564062434362275,2666133182772216854,1370823818544743939,72907839017845249,504967220700774402,72907533872924416,217584574522654722,433230672446882305,939570070688891393,217584709679645960,1103666198245101853,4756089292291309890,2594358181226615809,72907671161996602,144399978798585365,1585269272206386432,226587364858987546,217368045742916097,1153259056035529217,594848759944704,167196299396055121,2450595155183423744,4504918183330304,22799481720668965,217650620232106291,214789597844996609,1585356129309885189,22799481720472903,5836667320441061910,144399983095125504,375793623825928448,3320842123124801795,33620741]

def w6_7 := unpackStates codebook 96 [1585268181317847558,14277818202254952708,5836754177547633409,5836667320444200271,5836667320443413760,5836667548225316096,12552658069998351360,5715349750002352385,3747083950447734068,230809828795220252,10728222715150733,5846605803057840722,22799481729794895,4827947861016689219,17024451364283089644,146722131504267777,2738544056358424832,139138798492930560,198248543600857600,211759342467699200,7689984356471296,9394791987221103186,127316849459155457,212322292439601664,5836754177539592704,5872220031178310077,5838278448550400364,108738408738783693,144939011378602065,565948964688128,5836667327827083345,22799481746440960,4827947861016699715,2757047744773358244,8143144744094138408,5908825317881434624,1099722746646102050,7656769525799518242,2452002189452984832,115180440650662656,80840494279557633,144444165396168706,0]

def w6_8 := unpackStates codebook 96 [3674938580213697030,14397010421485597,5836682992729391683,122763772045505359,4045640188154740995,4838273722571948291,875106050485911811,1235394020675551494,226587704144560390,4410150282995040560,2091416252923773441,10697436394749954,4850184385502118482,2104306991420678658,5702068660601412,4827947861021032756,4755872684473073958,4778126790445105259,2666153034916037000,22799481720668563,22799481721521701,4576167629816116,5647096619208258,564062433953046,144399984020029521,217582214655791360,381422784057704961,11391292655372730627,22799481720472833,5836667440700142614,653110544515840,9572637324935249,2666148576739987266,3675026356409796099,72907766003405825,128358177137819650,72903823458304259,5836667320793244928,1531786853359629312,527484403346125824,19511933732537088,523262013145616978,6001134704656423,13421290321661141586,4778126790461882372,4755802861172950204,391]

def w6_9 := unpackStates codebook 96 [9577854430153223,9578064834268979,433214178766881060,2594096758577889793,291030862333809665,193381005615235845,294422834246255880,144470330367083269,162974020148347648,564075287609378,564062434067222,1585269272203311638,12323537460444332805,582654314271739137,1585356129309885189,370702552934861060,2738473570291286321,14578433816667509248,4504918183330308,22799481720668965,217637426092572979,217604347612103169,504426531477979649,564062434101748,144399983129776647,291891475094982912,72907551255102213,217584649538437122,22799483079239169,86412883382291281,564075287609360,9517794948413587537,22799481720472835,4755808911691547926,217584597809430549,291891479389929985,72907551255102213,217584649538437122,22799483079239169,86412883382291537,564075287609360,9589852542451515473,22799481720472835,4755808911691547926,217584597826207765,361418860965921281,226587704144560387,8288312512114458886,361453456860710925,3679442278798131459,14637846684495840771,217644083307545858,582676295880877057,1585356129309885189,167196299391862020,22799889757851904,1153259054932560721,2203419092224]

def w6_10 := unpackStates codebook 96 [3674938421266379526,217583228268057601,376637709453623809,366480767569756419,5983542395928835,144399983129776903,1972528205862400,144399983130048263,72907533873317632,217584597876539394,217327325258187265,144400116212630017,217300735367340295,72965945267651073,72906687949857026,1517715278597742850,6990238726580536584,1081499476894568704,73749897320464691,1518841178504585474,6990238726580536640,6990150684117505280,6990150684117177600,6990150684116456704,6990150684115866880,72982300849819904,144400189824721154,6990150684719186017,144450561201885440,27305276817473633,815433424176225331,5839269864439612211,5836754179141554433,27333107816415755,1319953061927518801,12200635469277521233,815520216869064961,2905119737003316802,3678123036642508897,137978815308759327,144444161102250497,162710223234203745,3363088]

def w6_11 := unpackStates codebook 96 [14357427214617863,2598593487113490498,11539348561875501880,4837992316348203778,435762847994216707,73765290221044225,144449453099606274,27305277085909089,27305620025706035,4900254009111219025,162714622367916290,5836772050233217387,1081482983199867272,6990150696940741652,27305276378326016,27318814064640307,376355219774243108,207751624184168707,5410230944000967429,12471875159717905157,1513316136031290627,1513316136031290676,27305276109816707,6990150684113029909,5842858679044019456,1081499476893393154,73749897320464691,1518841178504585474,11827580724750436357,111467543964746497,27305276465152513,162715974294176051,5836772067411779863,5836771801123807506,1536132441111069351,1531788503950655825,2600073450634752779,1519138325230191105,5836771799798449667,1459751249552417813,144399979211130645,7705188312320]

def w6_12 := unpackStates codebook 96 [564062954484743,6796494796262409509,107299140771332864,564064483082242,86694301433987877,72941618937790466,564062436261890,3746997506731433554,144444165390991741,2666133182780220672,144453837690832387,1657888725307629824,504411207035408896,564062438032852,504405361634378774,564062434101754,144399979824665863,564062434104832,144399984169965319,564062434104832,144399983985348103,564063239411200,14917892299294967077,1585269272203308548,370702552934852868,295594935099457795,144400120501371139,144399979825725447,144399983112230400,144399983110592000,564062954460672,3113113251026765093,144400507669053953,3746997093391344896,217650620784443905,72907821837976065,2377902806622601218,1585269272203313686,3320841783839229239,9945098066430329605,226346563239215874,564235021058561,2666133182772065573,188347441383277385,216986579632259331,144400189841474049,2666133182774584576,266332502606557445,564243610993153,649419945909754932,7601211650932738,7008445850221281874,18245208162221359106,144430971251458305,3113113251034772480,14357428002882049,4838273383286388773,73041815858708739,564075438604290,226587364859187493,144481548786336031,16948171306311889920,144463956600291585,13417349198450668544,163256809342238977,12124534630443533056,5908794189079904769,7809661768677982868,1717641569]

def w6_13 := unpackStates codebook 96 [2629541435799775750,73793881812107551,2675419662244904962,144453837690835718,144399984020029454,564062438757888,1585269272203310102,2600265843459949882,217604346370720003,1657888935675822360,5908742854511251968,1972528879042567,2666138684591833878,421094403474915841,5410512010939139332,134271260505998085,370702552934855684,144400116206403843,564062437250560,609963971147006756,217620838961185540,1297600755653411329,294422904056074496,72942700931908357,5139118707184130,1513229274612696342,4258724094515740931,72942700931908356,72906838290466562,1972528207953922,2666133182772165654,312461413522211075,144400120501371139,144399978902978567,2666133182772225280,1585356129393836291,5198561353476028676,72941760300581123,564063140904962,1816076558344062245,144400262855918081,2666133182772684032,1802324957842178833,564076107268609,1383730994116398132,564174891516417,2684989811497894196,3909968910820245506,22799482076987394,127229176259421763,5908748352065851904,5719659761500167,5908724851379545938,23734058354868238,13641966750915371602,6990693146993688579,6998137675563557153,4224542743421195,22799503211960613,268566820]

def w6_14 := unpackStates codebook 96 [564062437579271,22799503211954981,1585274774022735894,3392899399368639268,217604346370720003,2666139028173554177,235900219856912665,72915307597332993,144400034970994434,504967315156500487,2666138684591842560,22799503211954572,2100084831336600357,279224435322847745,1972683646437122,159372011540458548,4755808912047079431,3747002595784523783,508698950312772610,4827947861101986560,2833327202844545031,4030809660084736,2473039507532813650,1052584823181824,6998981965422592081,6992789629529448766,1081466443297587599,1972528576004103,15998756270094024981,2666133182775690241,72941601420280581,144399984036806658,15134065081408758784,2666133182772216836,3459649620714521400,361424848150331905,577268923414741251,2595223474561680133,72907675440120067,564075287609346,217604487987200308,291041857449165313,720020687040873221,18376656813115507972,504405361634378761,564062434101888,144399983130084359,72907533882558208,217584600242126850,361425445150786049,291194689565098243,759145708803654405,11170897409322714372,1585269272203298818,370702552934851588,72798888213479683,564075287609346,23080959163367732,1972528205862433,144399983130086151,72907533752796928,4224328021639170,29908916657744466,29853059250061875,144399983129633799,3746997093777220864,89060489232897]

def w6_15 := unpackStates codebook 96 [144399983130086663,72907533804635904,504967220700774402,75440825702680320,5908724914482053122,3746997592630755715,216621541771837779,144403273627992577,564101088810496,109020975974122292,95477191750796032,144399968434978818,2666133182776288512,4396398343207585297,564076107268609,5908748008484439318,423627536653746194,294422834246255936,760553083687207685,10306206280867579140,504405361634378762,564062438491618,504405361634378774,564062437442771,3746997094045778966,3316008352181518595,361438059385914117,144400184925880604,144399979828152064,144399983095059968,144399983107380736,564101089072640,95477191743177524,564063476449282,4617878476522128165,380296882825528069,217652819254182147,72907753118499329,144399983835480066,564063574955520,2666133182772135973,227753938122769205,144409879287693825,3746997093318079488,130943038808719797,564260790862337,79996068024102196,5836667354803863554,653110359966464,691880576779090,144430971253948995,5995417012546515968,14357428002882049,216728194399711570,144400202726375937,564062376699136,230809489510253349,144449491771064833,1235393681390187520,85571850368844038,3746997094317293570,163256809342238982,1370823819601789696,3942853864587777,1585269272203311382,3753187348066796875,376637708128289541,1732765548678349059,1972529027613185,86694301435167525,1320117938501457666,0]

def w6_16 := unpackStates codebook 96 [1972528205871879,1585274774022734614,16359044201545008643,1585269272203297797,16431101774091453753,3746997093341135877,291203485658120479,761397508617339653,11891473349701993732,1585269272203298819,230809489510237444,144403273627992577,1585282470604317952,10522379084472845061,504405361634378762,564062434100709,504405361634391062,564062434362508,1585269272203297814,7063614617896944389,294422834246255880,76899843280276485,3746997093344215042,1009370589334470931,73034119282708992,564075287609346,1585269272203315990,1235393702881463301,144400120501699073,77446300648472599,1010778845306947330,73034054858199552,144403273376335618,217584580377903111,72907766003401217,217584600460230658,361420359892730369,762241935141372163,13981143576801903876,2666133182772217859,361438059385914883,73749901346996483,217584580411457538,144463746767520257,72907533883606784,72907775684313090,564075287609346,2666133182772217878,2595223474561680899,75440950230515971,3746997093344215042,72975845161042219,564075438604290,226587364859187493,144403483460763981,7377213948526932992,442760146972977957,1009370589334470931,564131120092672,1370823818628694324,77412228919198209,1513217179988000770,348473717782811398,226587364858987780,361501861091606790,73749901346996483,5836672822263676930,1972528205862400,2594081090553905942,578125442973106689,361438059385914117,291210082727887107,200980829986423557,582653210397967676,361438059385914117,73749901346996483,144417566743724034,10903777677915796480,3]

def w6_17 := unpackStates codebook 96 [144399983130089223,72907533883803392,217584600560893954,361425526755164673,291215580286025987,764493733361156869,11315012597398570244,504405361634378762,564062434101918,144399983130091271,72907550934173440,144409878735486978,86694301433803776,216989878167122178,144403273627992577,1972528205862400,144399983130091527,72907533884393216,217584600711888898,361420377089376769,73749901346996483,217584600745443330,361425573999804929,577538303763546371,361438059385914117,73749901346996483,504967220700774402,72907533805422336,289593800640233474,2882940378783220485,361425578294792448,4540992948384432387,361438059385914116,289898365355950339,427286711261790981,294422834246255679,427568186238501637,4541598757833344260,12688329008769860668,582653210397967362,217620838961185540,1153485567577555457,4505803549593856,564062460642326,2666133182772065061,226346563239215944,144400164071670273,2666133182772225280,219591163798160198,144400035222651393,3746997093391344896,144428772228202771,4827861016727598080,4827861189667062309,5836667411708772918,139122305810187008,12489044781114261506,139983223501488132,748020095275520,5908745053530138962,13425793608024327067,6001134704656387,5908760446692853842,689157396974535367,7007144866224451169,792706151058661667,144403414742139443,158470480976749568,12094899683344]

def w6_18 := unpackStates codebook 96 [1585284725478801158,222365261699810053,4755890267213988353,4511304816853013,289257350078206003,72942700931908357,5836668043320627202,12035588597924045824,2666133182772216835,191493144385290499,4505803549593856,144399983129641735,2666133182773011712,22799484975186179,144399983129590023,2666133182772684032,22799484555755779,144399983130096903,72907533806012160,504967220700774402,72907550914447104,6359927105678082050,564056179343362,2666133182771997989,361438059385914883,452251466465539,72497622027491395,144399968787300354,3746997093391344896,72907611015627777,527484185040918274,72907791504115456,144399983130836994,72907533885769472,217584601064210434,380279252068598273,217584649533260035,378871881480012289,217584649533260035,373240822872670721,217584649533260035,144470331690582537,144399983200438016,433230671127266048,72907791773204993,144399984254910466,564062438168064,1585269272203310870,294422834246255918,231131637843297097,144400138301866497,566254931092736,84781142628184372,3746997093763645442,145116031420091651,4827947861017182976,11192008033934777089,162974021586190337,564058008059944,84218192674758452,564056179343362,142185546024878388,72963750533136643,564063476449282,2666133182771997989,437171320795497996,145888713837117953,4410149943712429056,564076107268609,38011188]

def w6_19 := unpackStates codebook 96 [18298076855024647,3746997093319312933,1009370589334470931,564062437578240,1585269272203315990,4185532912294364468,217604346286768901,1657888935675822360,5908742854511251968,504967233552121863,72907533885900544,217588969549266946,72907534075167233,564075287609346,504410863453799702,564062434101945,144399983129786631,564062437578240,144399983130098183,72907533806339840,144399984322019330,72907533886097152,217588969566044162,361438060711248385,366480767569756419,600675297184055555,361438059385914117,152281484273779468,156573754363822848,34711582659461888,3753187348066992933,866122692628120325,152281419849597443,5908748008487649287,3747002595885187079,1585402660954179330,18088426458455279107,1585269272203297797,18160202556025013562,27305276109816837,144399983129787655,504405361684587776,564062434362586,504405361634378774,564062434100734,13548798013698278181,504405361634378762,564062434361844,2666133182774248470,433230671121548037,2377902807442260481,4827861188559963414,361421017039505154,72907611015610627,362546921241315074,217584649533260035,361425677079020033,577217246368235779,361438059385914117,73749901346996483,156501199532982274,191774619211023104,72907533886293760,217584601198428162,361425689963921921,291257361727881475,468945007814968069,294422834246255880,775189782476161797,14053201170839831812,504405361634378762,564062434362106,3746997093492130838,73749901346996483,504967220700774402,72907533787531008,504967220700774402,72907550995187456,144399983130836994,72907550934238976,144399983130836994,0]

def w6_20 := unpackStates codebook 96 [144403273074532615,1972528205862400,291260660262869586,776034207406293765,14269373952953615620,504405361634378762,564062434101959,564062434121991,366480428284379941,2666469629018310147,6576099890391351298,433214178451390466,504405640756747009,1585269272203313160,14922114423945626951,4761993664597787905,375793283198157573,217630829021626627,216700565244084737,144400275740819969,2666133182775371008,11458605508877943593,144450762460758273,2032249340460610560,572859315388929,167196252151414865,5908829850704044380,11192008030467260510,8449597336098897921,2248422285801357314,564587208376833,112647165322537780,14357428002882049,10963168876510263333,235072287517246209,72903862129787393,564075438604290,226587364859187493,144463956600291632,86694301434000384,2666202457373147716,77462793233715974,1585282470607323138,9373679683025175865,5410512010939139331,116554829647643397,1585356129309885189,4185251437317653812,12904502198922183429,12544213820694004994,9878082841290671363,9661910059176887554,15714747958362834179,11247177128011302147,16363266304704185602,5194339228825355522,433230671121548037,217582949095178753,217584035721904641,217587441630970369,217583129483805185,217587454515872257,217584207520596481,217584040016871937,72953851002487297,564062436261890,86694301433987877,1585309959501906469,1585269272203297461,1585269272203297712,2666133182772216288,635517760176387]

def w6_21 := unpackStates codebook 96 [564062438623239,162692545866957605,144399983106135552,144399983110788608,144399983174424064,564062436922880,226587364859019045,564272803479814,144399983106201121,144399983104955904,144399983110854144,564062437316096,1593817970797249316,226305889882277161,792706151056671233,564062398579990,18024813092227201061,183562366779196161,216621541771837699,144400249971016193,564062432470272,2666133182772004901,10098477748055115455,120793446972719875,216962390376448259,72907431247610369,144399968636305410,564062414644480,15863085271089381157,235916712447378179,144400494784152065,3746997093576484096,144403483460763907,162974021011452928,144399968653082638,564062375126272,2666133182772000037,10602880906320609745,116852797298770692,168886308876452099,72956053951758848,4755803594525245442,154812349875027970,564076107268690,144453837690852148,144399968669868800,564062377682176,2666133182772007461,144452738179203885,144400082469282048,4759004083908588288,564182661794560,10607103030971195700,72508617143746817,3746997095391035394,144481548786336043,16948171306311889920,72492124469330177,3746997094317293570,73803618536456703,564064735723522,10102699872706079028,73146333887856897,73356340613939202,564056129011714,1744018964306040116,144398381911900673,3746997093319324672,132913363645694393,513]

def w6_22 := unpackStates codebook 96 [564405997996039,335293871900660532,144398695444513281,167198498416833536,636617271821056,5836667320416678942,3746997093319455744,138542863179907820,564088992170497,4686946489874907217,144938727453184256,13493628917167833856,565764281074178,144646539955036483,11764246660276896512,4827861292746277378,603919646589371,144858745699202371,10467209967574991616,4827861378645623299,566043453948460,136307556040806979,3909968911944318978,18033257343042650114,565961849569799,150381304876285507,565708446519552,197950575940450115,4827861010574671874,605019158217455,190632226819541857,4827861007856762882,144889532024750737,17312681401160057600,565034136633858,2189031241771260739,26548807796720195,1094366257071186,1406627559428690,776607396627282,828284443288658,15227233746735337298,9606740970524770306,17461018712169644037,19511933737762818,11192008055409611346,7733243525572198408,4593759613440512,777706908330066,749119606400082,174674]

def w6_23 := unpackStates codebook 96 [273877355708352519,259047138620756480,1013002397831680,2443467024485970,1048186768824914,1072376024636242,751318629339218,2833327550736908626,140264698398659072,109865400933175808,5908829425500967168,4030810907869235,426962699006290,6990016947696005201,9318579165317124608,9534683367662026753,14290484591865233410,17028673165323272194,15083118140106866691,110428352238714883,5908829511401689344,9660310727295016,709537187415890,1599042094290770,2522631861681234,5908858303227998546,5908725551459205848,5836675563808359358,6990369890597691648,205301922165490081,15735862693510487393,6990076321013129474,2405322841980470174,12853556793099528801,13718249923013402881,7018403873888952577,16600583104756777719,6990135694635458817,535878800728331]

def w6_24 := unpackStates codebook 96 [14843866575182039047,12849170307042205953,26531556245917953,4755918038203728706,5908765670497059227,110146876205039630,7296394694188225024,4755903744557466112,5715351194470295808,171474383745977169,8445093736318579712,4827861232972464130,3747011477991596546,4224542719869478,3683381692388616258,18577426879638031,9017332362511328267,564234752623105,1383730994121737765,3942853864587777,5991194887893127204,3943136460158465,154868412065382692,3693514713153601587,1158044279605445376,1081466490186642176,564063290851344,1513211678165145621,120775854786675523,433329721623838979,603637051032065,433267049463480899,85571743363629569,2594075588787699714,4396376447430820102,564076107268609,5549303355140015652,144449594229653766,564075260749056,5982509836972145956,564131941843457,15651134613626332980,144428772228202753,6359927107988042752,3909968910820245506,1604125902395080706,605019163394050,5908742854507692611,4593761381384199,1031887433500726354,6001134489850368,100178]

def w6_25 := unpackStates codebook 96 [9572352627247111,2549387450961166417,1315626552895039073,4224542901813760,82190702930369829,2377902962061083204,4684348567200208435,5702069096952576,4765090049362510146,3674959364331929992,5646001403265044,1379227394494367253,4505803549573633,1445657684056477250,144399983133591296,1585269272253506816,2600265843459949896,373541483384472325,361024737469661443,251925696203587843,144400262855918081,2666133182772684032,118823122135745297,73749901346996483,564069332680706,80277543000806196,564056196120578,4827861158498402385,611616227985388,144887333001508419,4827947861018034944,145161111396811394,10395152373537260288,4827861163897258498,1176002484137627394,5908765944252224000,108458026344775694,9971251397869588992,6990641469969752329,6998137675563557153,119627148570345995,158470476685052753,3674954982628786191,1585555154134896642,2594075867861811202,5631917602117121,144399983129641991,4224328019547648,1081482947567091793,72907533756073728,564062435213314,106849]

def w6_26 := unpackStates codebook 96 [11601273752587008774,72907533756139265,1153485567042125826,82193641174487296,361417890303315970,72907606720643331,215336066001993730,366480428284183812,72942700931908364,12179704065139321346,1585269272203297795,22799559046529797,1441715943461018209,72907533767542528,564062435213314,361418096461929313,217619833905348867,144399983431385601,271631050466132921,5194339228825355524,217604346286768901,504492218767835649,564062434100166,1513211678165387286,125363017297756933,361417903188327761,217619833905348867,144399983414608385,215618071274873088,366198953307473156,7805138793077539075,564062434117383,5194339228825551653,370445258640655109,217631928533254403,564062970708481,564064480990753,875105711200355877,72920869579653379,144399968686637058,3746997093391344896,77462793233695739,3746997093780422658,2666469629018309050,3909968910820245506,22799482076987394,154884904503640643,162974020133208832,4593759703662607,1031887433500726354,1589146490851840,260752482420925010,6990606286616338785,181939618066096419,792706110361504609,1153485708691702323,6989588825098097920,3684225979376543009,513692001124750338,564062434099663]

def w6_27 := unpackStates codebook 96 [564062433955590,144399983129591559,564062551610880,125644492274467620,144399983129624583,6989588825047897344,217584838635442528,144403273627992577,564062438561280,1585269272203306006,10022198029366527279,366480428284183810,5054446165400159945,72915372021514499,564062637588482,433230821411914036,564406819750401,80277543000806196,564057722847234,358109837690994996,3909968910820245506,22799482076987394,144648738978276931,190930194415108864,5908740655483933184,4030810287112212,5908728914418603346,12277130759689535522,7018403873886724353,6990135695102771959,12272627091367682315,2540605235529666817,144436245722968843,222122239770951696,82229592718442758,361418023447303170,72907611015610627,197950577265607190,114568012140511234,226587364858987780,433195581205250310,6989588825852871169,433213518618255649,141027099627487745,366198953307473156,5715436680140423427,231095590271778882,144446163171410433,167196252147233792,1585269272253506816,2600265843459949896,373541483384472325,217638525603021059,564062953931265,144400262320496225,0]

def w6_28 := unpackStates codebook 96 [564062551619335,3253006314451964197,564268508512515,564075287617121,1383730994116550452,564174891516417,154531085567394371,156573754369524480,150381304879661824,4827861163897278720,4836409703829340699,5908725624473652994,5719659761500167,1536290484392044370,9660309256229376,6990093913711247441,136903621788000574,819938751974377057,129849167798452065,1081482982864338513,144436374322430720,564075286560784,504425157107129953,564062434100097,5836667410601674006,162692545171702528,144400137751234304,3746997093760574720,90916765370026243,564075287609346,1585269272203315222,3392899377877157156,371852633524208389,144400116206403843,366492515413221632,219591163798160198,144400035222651393,3674939499304723712,792706151056671233,16083480177853989669,144417777111924995,663155053738931200,635519079809537,86706735351401313,568414275895845,622611344272451,2757047744773363267,1320117705235431426,479744]

def w6_29 := unpackStates codebook 96 [4505802996264455,1031887433500726354,1103162351374848,6998981949897318994,2189069794444116402,137184972986452833,12849053133342625377,4755809186553676289,802557733068933888,792650246135939635,4559674988953892,6989588825098097931,1441716085026996747,110908884651356928,366480428284183812,1009442933800567043,2549319211963011584,6992789507428916833,792706109690413518,144399983095186439,144399983107446272,144399983107511808,144399983091979776,564062437578240,433230671121555252,217583327052300801,217584194635694593,217584014247068161,217582214655771137,72907839017845249,564063291899906,12472156226656273189,15642690364324906243,11679522692238869763,226587364858987777,360743262492950790,3753187687352369411,433230671121548037,217584018542035457,217584022837002753,217584027131970049,217583228268052993,72907766003401217,564075287609346,564062434599190,564062434599446,564062434599702,564062434268950,10958946751859786533,226587364858987782,363564609329824006,362145139818365187,363565708841451779,363566808353079555,361047827213844739,144400184925881100,226587368180826880,144403414741287174,144399983257785856,144399983257851392,144399983257916928,144399983258048000,144399983173047808,841071419700884224,33620741]

def w6_30 := unpackStates codebook 96 [144399983124022279,2666133182822425856,1585356129511276806,5836667320441046241,144399983144211968,22799692190528512,564062434602262,564062434602518,564062434602774,564062434603030,564062434603286,564062434603542,564062434603798,564062434604054,564072148011286,1239615806041228581,564063222366721,144453837690835764,226587362834120718,363583301027496198,363584400539123971,363585500050751747,363586599562379523,363587699074007299,362147338841620739,363590997608890627,363592097120518403,363593196632146179,363594296143773955,2595065239343071491,72907675440120581,2666134106177470466,846700919235085827,846982394211795717,847263869188506373,476279849883861765,72941601420280581,72907567043837954,72907567060615170,72907567077392386,72907533069975554,564075287609346,564062434270486,72907537515937873,18298076857171970,72907567094169681,72907567110946818,72907567127724034,72907567144501250,72907567161278466,72907567178055682,72907527734820866,564075438604290,446982271626380069,236725833081815553,144450561217921537,14705941641831855104,14777999235869771019,14850056829907698955,14922114423945626891,14994172017983554827,15066229612021482763,15138287206059410699,15210344800097338635,16507381492780041483,16363266304704185604,1235393681389978882,89231025066082566,1585269272256708610,1585269272203299796,1585269272203299797,2666133182775362790,72959193606335749,72907567362605058,72947120001646594,564169810444290,5280494752381338420,72960451998253315,564063040241666,3257228439105635621,564170596549121,34145076]

def w6_31 := unpackStates codebook 96 [4827868709119329286,162974021481143041,3746997093813977128,3675501568737804587,2666133182775567616,435763945911944003,144403333757534721,3746997094095987968,144403483460763965,162974021246333952,564131172515905,4030809963102516,564062434613014,564062434613270,564062434613526,564063138646550,2248422122571629861,144403273627992577,162974020726240256,442760144880795687,363623982958510593,363625082469351683,363626181980979459,363627281492607235,363628381004235011,361280923678933251,144400184925880593,4045639900425434112,73749901346996483,72907567513600002,72907567530377218,72907544964956162,217593218362007810,217587441630970369,217593222656950785,226308853761835521,144399983683043841,226587364861621248,564272803479814,1585269272471807265,2666133182772216236,144453837690835715,23734058237427719,72907567597486161,72907567614263298,72907567664594946,72907567681372162,72907545032130562,72907567698149378,75440807138951170,2666133182775296002,433230671121548099,217593261311656449,217587458810839553,217593265606623745,217584040016871937,144403273627992577,17083842246207419392,17155899839121392907,17227957433159320843,17300015027197248779,10310428405518238987,370702552934852868,90916765370026243,144400275725484034,2666133182774977792,10026420154017186462,208613639706444546,72960451998253315,564063040241666,3545458816144114981,564243610993153,10161022358916242484,565064201404929]

def w6_32 := unpackStates codebook 96 [572858529219591,167196252151414865,11261485880271104,11039448595198770484,144430971251458305,86694301436425216,72905206454563586,564063291899906,2666133182772017701,4838273383286375052,216962390376448259,154533112909398529,1235393681390187520,84164475485290758,3746997094099189762,89284742255542667,564058041614338,16357412496224618036,565850180420097,144602559489918019,169803078271582976,12344929536159400704,28519133697146882,5908724378933143378,3746997661601890948,144444096672694821,3746997093609645312,363649271725949441,363650371236790531,363651470748418307,3387468975830073603,72907675440120067,564075287609346,2810882784747651380,861337618032710144,478813124674257669,235072287517246213,217593304261329409,217593308556296705,217587467400774145,144400202726375937,144399983263028736,144399983173899776,217584211815584000,4827861004983468573,144403273628000770,144399983263094272,144399983173965056,72982311923482721,564062436261890,564062434621718,564062433959958,162692546605155109,564063143269888,230809489512662309,72903823475081729,564063526780930,3541236690603674661,156501409901183235,72920869579670016,144398853538643970,1383730994116703232,564174891516417,2684989811464536372,4827861011312869378,566043453948460,144963]

def w6_33 := unpackStates codebook 96 [144885950077010951,4827947861018034944,793857109262886,1176002484137627474,1574852839625216,5908765944251462226,9660309519335438,690846246834830162,2189069794444124513,1081482984487511649,13985365761598759936,226587364858987777,1972811623181313,22800002770281042,564062434622998,564062434068758,14362542230391030565,1153485708696027138,144399983272269312,144399983272334848,144399983272400384,144400163494761984,2666133182772225280,2666469629018310147,162974021636521986,72907570332172327,72907570348949506,72907570365726722,72907545216679938,72907528942780418,564075287609346,9950140437526348084,10022198029366527244,10094255623404455180,12616271414731932940,14705941641831843078,226587364858987778,156501409901183251,197387625990341376,3832305997209272322,72947257858720003,564260004757506,79996068024102196,5836667354803863554,10953407404125012736,7008445850221306115,2248422285801357314,564587208376833,144453837690841908,564063291899955,9161729025562067749,73759796951646467,564075522490370,5563071448318149413,564256495895041,4410149943709395764,564076107268609,86694301433707060,565708446499396,33663043]

def w6_34 := unpackStates codebook 96 [2383532306157470727,5908725547164254546,7377214366923456000,2666133183244041809,144453837690835718,72907527768375310,564075287609346,162974020147478836,72907570466398464,72907570483167234,72907570499944450,72907570516721666,72907570533498882,72907531727798274,4505802998349826,144436256986693713,72907531744575504,6989588825049923586,72907532767986393,269092281106366466,217594008635986176,217594012930933249,217594017225900545,217582953390146049,144403273627992577,7377213948526932992,564062434663446,564062434663702,564062434663958,564062434026774,86694301433987877,217594034407931906,217594038700737025,217582107281588737,564062953931265,1607503876793126753,230809489512400181,14566048579765410561,235916712447378182,144400013747814913,2666133182773011712,144452738179203885,72761294987354368,3746997093394546690,144428772228202771,13475108863523046144,4827861159602291201,4827861232616735276,154884905828876822,6989675682156200704,2060485042258718,10759662547016618066,2833327152971251717,5908746153042530816,2405342631074791458,16600583104018595425,6990135694635458817,11]

def w6_35 := unpackStates codebook 96 [13763002664616264711,792706369839845633,2161765492296974899,201841747825918244,72942700931908357,184721253360206358,141606102579150850,72942700931908357,4494873912789697068,141887585678073441,72942700931908357,2549318873765642806,371852641868783201,230809828795220252,144470331690582537,564062463927552,875105711200355877,72920869579653379,564062822137858,819936615768195153,132578171669250113,564076107268609,80277543000806196,5836667320544788482,18308384726073856,571638692449105,611616227992899,587426972186179,162974020747329617,4593759703662607,5908727003158156370,4030810287112293,22799620518188370,2549387450961194081,6990025743621234273,125925974974988775,7296462864465882193,3678072287237521920,2597169675389374210,792651345647632897,564062433955862,22799533276726053,4756309597678019425,72907523557296896,1972528207953922]

def w6_36 := unpackStates codebook 96 [564062377411590,4756240328445476449,72907524161276672,9572352579141634,13790316045734576209,137646855843496449,216910713329942787,72915995412398593,144400016233267202,564062383056128,2666133182772722213,13485184667837727462,122763771809694476,76904400207085827,3746997093344215042,216911812842357249,72916034067104257,144399990396354562,72904192842289408,144400016350707714,564062563935488,2666133182772724261,14133703014179078796,483896166929466124,216621541771837699,72916064131875329,564102131154946,921871230691246900,73034119277314307,144400016552034306,564062398653696,2666133182772728357,15286624518785928403,195384315801043724,218067399562363139,72907426952643073,144399990513795074,564062379844864,2666133182772329765,15935142865127278270,486147966743151372,219794732329599235,219554382285373953,2666133182775296002,13845472638027369695,927782205202170630,216644631516020995,72916180095992321,144399973635915778,564062463337728,2666133182772732453,17016006775696197315,487555341626704644,216634735911371011,72909462767141377,144399990681567234,564062566229248,2666133182772733477,15791027677051422408,929752530039145219,73041815858708739,144400017021796354,564062463796480,2666133182772141093,16871891587620343017,930878429945987852,218083892236779779,72916227340632577,144399990765453314,3746997094117156096,84781142628172283,3746997093763645442,146722130178977539,5908752403343102208,2]

def w6_37 := unpackStates codebook 96 [11261212151317511,84218192674758452,2666187063106469890,14710163766482502893,490088616417100550,219811225004015875,72916244520501761,144400017172791298,5908724914486781184,446982273473118303,144647356871082497,564062464124160,2666133182772334373,15070451736672143056,266034534955418374,146651984739565852,2666133183845650688,76899843280285964,11976197319541587970,72522910794907905,564057286639618,79996068024102196,564848382705666,90916765370026307,108755993677135899,564853748031314,11261485854650179,135446638436097844,144398394796802561,3746997093317358592,72597677585596715,564056095457282,143890887737425204,564076107268609,86694301433706548,145120429466583716,8017251770271286016,6576099890391351298,5908725743394947074,21482259044499548,5908724378933136978,3674940136283439814,4506031451275887,72909518603681874,144399990899671042,564062464517376,3746997093575796005,144403483460763907,162974021011452928,15358682115312058382,355262102572696326,144444165390991619,564062392755456,492621891207503668,218098185887940867,72909544371520001,144399981185662978,2090516301918261504,2684989811454050306,162974021015764994,446982274111635490,72909548666487297,2]

def w6_38 := unpackStates codebook 96 [144399991015015431,564062464976128,2666133182772337957,16007200459165205649,123045246786405126,144400184925880593,86694301434000384,4827861391530525238,72909574436294146,144399991117774850,564062465369344,2666133182772187685,446982271623430609,199849437655204353,564062465434880,2666133182772339493,10602880906320611044,329929354668737284,144400184925880625,564062465631488,3746997093340913445,2666133461894584321,72959193606328625,3746997094971604994,144423274670063878,2104306934496834560,603637051032065,197106151010247747,15006838392661147650,4827861232616735234,587426972172989,162974020747329617,527484172156011218,1567156257968640,13209620825910547538,6001134704656388,22800002770281042,6992299534523113825,819938696141627683,73035218789794355,4827861188563173378,8886165162160031490,72909621680951552,144399974072123394,15587521346215687168,216730393428164610,603637051032065,144907124210805827,84742818601517568,3746997093763645442,90916765370026243,139999814876266523,6868552388191584353,2882940378790839040,3113113251028612096,513]

def w6_39 := unpackStates codebook 96 [564380463072263,138261388203208756,144398858653270529,5995417012544091136,144398777048891905,4827861007684678656,144648738978267839,14445534358160128,125538191800381778,13713854907711316065,564062377616641,13763339110859212340,2675982613302215170,17088064369734125292,499377290648552198,218124574167007491,72909647450735105,144399973250039810,22799559046542336,72905219339639393,15807916175657205762,564062411957506,22799489186267444,2666133182772343077,17520409933961692914,119104597112455942,144403483460763907,7377216147550188544,2666133182772343845,17736582716075476725,501910565438948102,216685313446248707,564076107268609,502192190706024756,218135569283285251,72909690400408065,144399968804077570,5859008292893831936,72951657230516815,113773065234677787,564076107268609,1383730994116600116,564174891516417,154531085567394371,175432577806254848,150381304879661824,4827861163897278720,4836409703829340699,1176002484137627394,5719659581035008,5908727905101293394,9660309519335438,13718314526839996497,136903621788000513,2144816236129]

def w6_40 := unpackStates codebook 96 [792635738490733575,158482507623415649,11611720200168341519,1585605718449390338,144836755471794178,216686412957893120,611333632426497,6998137791523586626,144399969441612262,162692545749529600,181939618061574400,22799481854696485,144512335111913795,11687966941540398080,144417777111924996,663155053738931200,635519079809537,86706735351401313,4827861189667062309,622611344263159,2757047744773363267,527484170818224130,1097664792908288,5499458263852258386,5908746153042530816,4494910603593318434,819970009712386145,14871169537830653793,2544921165478977793,792706103464042065,158482657947902018,7864704419155345423,504967431068975363,2405204023887483392,6990025743621242465,123326768978461159,2450522470093029635,6992789629527150848,15349152684187976127,72616369283268865,564079499673602,18245207998991892276,72507517632119041,2]

def w6_41 := unpackStates codebook 96 [564182659695623,16227595365929577012,74168879701688577,564081697488898,22799481720575796,5715349410716685108,9454181526364717620,74173277748199687,564056347115522,564066061126481,9021835962137151028,564235021058561,544148304619968820,144399558732939777,3746997093417235456,544992729550096271,144404983276634625,3746997093519406080,564337227996493,622611344270659,9572635994381123,10607103030971568692,74190869934244103,564061162176514,3473401221217102644,144399867970585089,3746997093520126976,266613977583257494,144398450631377409,13057061228267189248,75917103189852429,564108373262338,13273234010374531892,75920401724735757,564108423593986,10030642278667779636,73353042073878785,144463956605468674,3746997093339444224,267176927536678812,144398858653270529,3746997093521437696,132350413692276165,144398399091769857,3746997093332431872,7580684420663869800,144398686854578689,4827861006795813888,5836667355874198106,7689985750811392,3747038880151372370,551185179037730725,144405077765915137,3746997093521961984,256199403444963240,799354667401729,14858501079209725236,75944590980546829,564082368577538,15146731455361437748,75948989027057933,564069248794626,16011422583815769140,17380517209822068995,131332]

def w6_42 := unpackStates codebook 96 [144401731164636167,3746997093333349376,552874028897996244,144411872404177409,3746997093419332608,332479122133551023,144398369026998785,554000057620382464,584189439115777,1972811623170371,22799835266551378,14498213109019685428,72495423004213505,564056263229442,180482634709801012,144398631020003841,3746997093373457408,560192378292471749,144398381911900673,3746997093319324672,560755328245892089,144401036201689601,5909327446829249536,564082939002882,15579077019588611124,74253542097027329,564082989334530,333323547063702324,144401040496656897,3746997093421495296,563007128059577505,144401757756195329,3746997093355435008,146722130178977555,5908752403343102208,11261485860868610,18173150404953739316,73180418748317955,564083039666178,15362904237474829364,15636972019080364295,4755803410945540609,564108926910466,11904139723654037044,75955586096824580,564070741966850,15507019425551080244,75958884631707911,564083157106690,15939364989778254132,73367335725039885,564109027573762,2104306934495697204,1945910182638780937,6996167211404644864,26830282767946240,4827861007001145169,4827861477429871192,592924530311824,2165952433084235857,86862794336338]

def w6_43 := unpackStates codebook 96 [2161730144765805575,10463075043626778690,10395152712793719041,4764245465518572034,2184529085257089039,16155537771892432692,75964382189846797,564109094682626,16443768148044145460,75968780236357901,564109161791490,16731998524195858228,75973178282869005,564056883986434,75974278297682499,564109245677570,17092286494385499188,72880252073935117,17164377065202581506,75979775352635661,564109329563650,17020228900347572532,2161730307924033793,17524632058613068340,144495842437497101,2549355564564103680,564109396698721,5836754177547634996,22799481786745635,17817084898700305731,156573755689140740,568418570883328,22799482613858385,2757047744773363267,4224611442032642,5908730759878925394,11067684386111504,6724437285187620434,2405204023887155712,2189118172502769249,137184972986452833,2544817185918930529,4755817983154147153,1171498884241818076,4755844370925896192,26249740958171150,8770]

def w6_44 := unpackStates codebook 96 [2400700115070551045,2184614504154873425,137167380799359825,2540313586023124561,564055994796881,4494874250985275971,792706108885109601,162974020122305076,819973307658993703,15723204294792570721,3943136460144897,14871179956387381329,138768486552846849,4827861059580919810,148050627954609658,18177372529636492032,578331355382285,1008317033890363971,4827861011296092162,146332091280395775,10323094779696530176,578898291065346,171491928130355779,16159759896557077248,567344829039107,1046597630723786051,4827861061963284482,148206758605753992,9962806809328698112,578941240738318,1048567955560762435,4827861010893438978,4918775565911197669,4827861012151730178,148216654210403985,14934780798125163264,564853748007426,1051664180304582467,4827861062265274370,17745027304662370278,571639796335108,522620212290883,571644091302482,1052508605234715203,4827861033542680578,148228748838309532,8449597334712369920,4827861010910216194,148230947861563370,8665449216]

def w6_45 := unpackStates codebook 96 [2738958235926332423,146344185908318722,579031435071744,1054197455094255939,4827861062416269314,148236445419703971,570904920087610112,5836667350140780546,17889142153518990080,5908752588026675716,27424028985655740,571749345012477507,4827861033660121090,148237544931330033,17456796589453886208,579070089757191,1057012204862089795,4827861062584041474,148246341024352243,15006838392164860672,566876677603842,4827947861017097283,148249639559237295,12773052976774529792,579108744462862,175432577804317507,12989225758990091008,579121629364750,4827947861017097795,146357380047832313,129287174720209664,145516253652603392,13205398541217186560,571712810779150,257623271003192131,4827861062802145282,145208390396805552,13493628917255848704,4827861391530525198,148263933210398396,13781859293521134336,579168874005006,574845569756741955,4827861011329646594,6989589172925629118,1063486136427545001,4827861062969917442,146361778094345924,5908752493537415424,5837154747644182530,14794608081910911358,5715455303146950913,453311555]

def w6_46 := unpackStates codebook 96 [145518169258525703,579190348861696,1064893504209995331,4827861063053803522,148278226861559497,9386346057208382208,579220413612546,1066863829046971715,4827861015523950594,148284823931326159,13781859293522379520,571729990648322,1068271203930526275,4827861010574671874,148290321489465044,18249430123874239232,566176597934599,5908725262322443843,21482258490851434,1069678578814080835,4827861063339016194,4827975700961165989,146365076629229274,12128756755084493568,1070523050959699970,4827861063389347842,423664164143761,579293428777042,198232050917891651,16087702309354733570,579306312958478,1072493328581189955,4827861063506788354,144581668768976612,148307913859944960,18249430123875287808,1073900704789168644,4827861063590674434,148312311722017520,16952393431192847104,579357852566030,1075589553324156227,5836667337541091330,6143754325503918848,2549355564569264130,4827861063724918369,592924530314993,5908724482012352338,5719659761500167,5908765944251462738,1536290484392035512,5836702852657467904,0]

def w6_47 := unpackStates codebook 96 [2377930294411199495,2189118172502769249,17537301200133809761,5715351323588387073,5908724921965677393,22799485047537680,5719659521429827,10683383088945485906,15515463757814825475,144603659006705666,6998137791523606784,5836667324068987366,181939618061574400,6989675682154531651,162976156333531427,5908732088399430275,5908732096989366408,5908739187980373755,5908739196570308349,5908724838494637823,5908732101284335488,5908739763505991553,9534683368685437022,9606740971833393167,10183201774116143119,9822913803943280648,12344929595304312847,15155175762800279556,10039086540825690114,10111144137027878927,10255259368271511567,9462625833887858703,9318510590833065985,9318510615730454532,16452212455583645701,9390568239883485187,10543489714392006661,10687604932599742479,10759662479812460559,14438821892965138447,1123456792267215362,1124019742220767744,1124582692174320128,0]

def w6_48 := unpackStates codebook 96 [397163395507618823,523719723143680,4395100164562002,4397299187818066,4399498211074130,4401697234330194,5908839611530314834,5908732127054136019,5908727853561679782,5908726650970836903,5908739926714746245,5908739931009714321,5908727668878086058,5908739943894618027,5908724477717385133,5908739952484549362,5908728789864548498,5908727673173053359,819936707318121864,5908798929599894098,5908725955186131862,5908725822042145524,5908726887194035128,5908724482012348912,527484117736095762,191211670774636882,1142597090687996416,620179533913149952,258765663816733184,1143441515496624640,30207982606045696,1560559188172882,2425874838447442,1561658699800914,2426974350183762,2428073862488658,546809466687058,5908740180117991009,5908728824224288740,5908740193002721253,5908727870741547169,10399374506300932112,16740442833194975237,11768468813355548687,16884558021304385544,12849332755213975567,11413880836]

def w6_49 := unpackStates codebook 96 [199005011903316999,1147382165119521280,1147663640147808768,622994283458810368,1148226590223520256,1148789540177072640,192056094337683968,1149633965107401216,1150196915060953600,1150478389915046400,1150759864810426880,623557233461056000,623838708612289024,1151604289944834560,1151885764798796288,401754951864963584,205583385686987264,1570454792830290,4502852304109138,2440168490434642,5908745053530272594,5908728849994089447,5908740863017619585,5908732251608189100,5908740871607554179,5908728854289059973,5836669301746041753,2443467030594967,1014101909210706,4652385885007698,1574852839376978,1191573737997643857,268335813036233216,1192418161577382400,1192981111530934784,626370883900887552,10471432154730594401,10543489693118496784,10687604936894709776,10903777719042048016,11047892907168235536,14939002937988481040,11192008095277645827,11336123283387056144,11119950501306826768,12849332703221383173,11624353659605876744,16]

def w6_50 := unpackStates codebook 96 [626846976503514119,18386033484452352,4685371233457490,4688669769246290,4690868792502610,4694167326462802,5908834113972384850,5908741056291147950,12705217667645049013,17677191559077036048,13137563100411723778,13281678322864095248,13353735856185278480,13569908699066138640,13714023839377260560,11264065689953107984,11336123249480302597,11408180878045741061,13353735882559062021,14002254199808720904,14146369451520557072,14290484639629967376,14362542177648771088,14506657421794082832,12993447947031150608,6868552419179102212,629186732927373824,339267507036377600,25985857889980928,2461059210853714,5908725650243466066,5908732333212567743,5908732337507533260,5908727900806318274,13353735882743611468,5908829716165558276,5908725753322670276,5836669413415192773,2472054332916667,476440722721106,2475352862018130,2477551885274194,4743645350121042,204440994673060177,34430107394986496,2479750908209746,1104978]

def w6_51 := unpackStates codebook 96 [109214494332617735,1215217634561249792,31615357493006848,5908727909396487521,5908728901533698258,5908728905828665555,5908727913691220180,11768468793105448981,11912583988580057093,15443406110145511429,15587521298254921736,13569908665226493960,9318510590480744452,13641684752847208449,5908741266744566020,5908725478444761797,5908741275334477222,5908741279629445339,5908725761912606948,5908728927303504101,5836674859433726182,2495144077100456,1104261862713682,4762337048324690,2496243583478866,5908852805669797458,7013337525896874213,260173038583435776,342363731699520000,275091212275634688,2507238704173568,1338457838692690,2508338210646610,2509437722003538,2512736257370962,1340656862162770,5908741335464046930,5908741344053956849,17605133966146404392,17749249154255814672,17893364342365224976,1223098935326933008,1223661883999539712,18181595064107684352,17388961184217169936,75167301640]

def w6_52 := unpackStates codebook 96 [343683149932594182,9390568248204984417,9462625778992807953,9606741030369099793,12344648128867205137,5908725968071057669,5908728948778340744,5908732547960931757,5908725482739732873,5908732552255902090,5908742005478920587,5908742009773884119,5908732556550866350,27309323277308303,4943756466386258,4944855977671762,4947055001834066,4949254024525394,10831720472461274705,12705217519272722449,17893364308005486597,8886165039205187592,646638181753049600,1268134930185605632,1268416405059424768,1269260830237217280,647482606683640320,1270105255022776832,410480676148498944,1270386729944306176,186145119855071744,1271231155074716160,1271512629906461184,269743187705025024,1272075580005044736,684637303610036736,685200253362983424,9827146326066876672,6992270946470682889,1273780998150097290,12565326262329510753,6994564527589974289,688594521635752333,13141804645474218337,5]

def w6_53 := unpackStates codebook 96 [12898311536157983751,6990045534686306577,1276314273091487159,10403601868575575905,6991197823122759945,205301922165494200,13502092650023598433,6994579920890126609,260471082310504894,13934438240020053857,6994586517960286481,1280817821263139268,15735878125328910177,6994593114780033282,1282506722948223434,14943244616681508193,6992279742566129937,125363058391452050,11412413467916342369,6990019146659619075,6992286339497877886,6990693147149361516,6994605209920014745,1285602947876590037,11124192179915970657,6990055430405447945,693098086584617372,12853556793099795297,15807984753541341441,6994615105264312593,1287854712424567262,11484471117788848481,6994619503311085827,694505427662078338,344632438067159649,1289262197915116385]

def w6_54 := unpackStates codebook 96 [16501191238054380551,6994626100381245713,1290950972752859624,12060931887272141921,6990607385382052105,7018403763427805608,696757244622082540,17825548511342079073,6994634896474792194,6990933941366622637,6998137600655559086,1293484247694250481,17753490951664432225,6990935039847915793,136903568490826159,18041706853776357729,6990297323104067857,1296298997629125836,12709459407663133537,18401995863347650825,6994795425182015761,1334016573960163970,14871187804326586209,6992316026313597185,1334579558877299135,5910330545186908498,5858903432611365576,193182018560918967,260454925775491619,13425513828246835774,205848509710750213,5839359268613083500,690265710807550355,9102058011174212945,7020075020798987105,5911424559232864542,692236069417078561]

def w6_55 := unpackStates codebook 96 [119910543447622662,14794612552965397585,5839373562132189441,108738442813311392,2189136795072052818,11552101532300527697,14506463084210245891,5838013466382586116,181060998400115915,792635661552083200,792635476866522690,1314199863594306,425794468151362,396670857197568579,336716640056984064,397515234914091520,4827947861560410880,452182752953043,398359707057844803,2815386384431858176,5908746153042530816,22799620518183303,5499458528886333777,26267332812820992,1096498176683089,21409978363539778,1009554272200995394,10827216780615959296,4827901696950861829,1575883637064654,5836776451214776898,26812690701238846,2471424010043360835,4836392261967171840,4778127203781074190,4755804149663138794,6719946175056708800,4755807448200335616,4755807473967827191,10110864465144154880,5839354870566310153,20523844001]

def w6_56 := unpackStates codebook 96 [261208782733116422,345458877440020305,413575849833712721,5693008708997589314,793651965837032770,793124200255695426,815520020381261890,4759004083908635955,2161730032730639104,13489439769264044596,144835592033665538,16371710555619270144,3171021445161550337,2680767824259121154,5908766701289210456,3746997592362320600,3915937179452441252,3185170982524616706,5908766701289210479,9572825845203671,200218869065987636,1099441430865523712,144836691044614656,11261210694778914,2882940379422467636,2473039317213852672,6989630885612962304,158503813851005470,5909772810246423939,5838272950969630760,12272709556828701117,5837142653041201409,4827860846058099040,4827902812195137605,4827902868029712400,4827902949634091073,4827902842259908659,5908767178030589973,9614417944714752,1601241117731922,2405204023885279826,819970009712377441,5692587600657800515,3674953808660864609,1082179145520055681,0]

def w6_57 := unpackStates codebook 96 [792639594666722310,29908915391303475,5494954930244424258,119627148575982080,5839850742919307601,134037112331830717,200410639540900096,564057335930449,143028917836581729,143310476040733185,144398420298170881,3746997093393179904,73060571980890387,3746997093780422658,154603429526944257,159388504133747456,1604125900947473152,605019163394050,5908730759879787075,1464232898944042383,5908738456462774784,6989675682696658965,4494910605406307035,6998137565104644961,158482507630399755,564057688244239,3746997093391261989,432788826914554369,2522017995518116353,3746997093391243813,3099564120131764737,564586939941377,1383730994116700965,564174891516417,2684989811464536372,3909968910820245506,4827861033794338818,154884905828876822,1103944866242642688,1563857722495488,2833327202844545106,1099863816032768,13714023962701206866,6990605186063466499,694787047105126689,7777]

def w6_58 := unpackStates codebook 96 [792635738457179143,2666147481524043842,2666220039962755353,22799537571693218,144481484362678835,3942853799903246,3746997093609368357,1369656296077132289,3942853864587777,3746997093316494885,72541602492580120,564056867209218,5995417012543805492,564131941843457,6652379606122889524,5908806626184483328,6075918854546128910,21464666023154176,3674939499739189285,144398553458934273,622329271231232,16429433965259915843,5908778795917115905,3675501470574183110,2666148575910634496,658651505666097644,3602897303528017921,154531020829425680,5908778795534647347,1009371346120999620,12777275311883957248,4755857290558701569,197934084092198928,3675503472280604162,11904139934126453760,119402564774789634,144648674553744386,1160577404311306291,158751955630502656,3679233087910445778,3694432736651268608,400329985506099968,621850791414546944,3679514562919481856,13353454718102622464,7805158515596415237,12849053193203722833,280984935192350977,622132266391323136,401174409725035008,3693306837556544256,3700906661928977152,3693834950760485376,14]

def w6_59 := unpackStates codebook 96 [34396030858757127,5908727028927960402,410480676573413416,7007144866224296192,192601500711543075,4837254127430681088,476149790736460,2549424833825734738,7652460203715225185,3674954911863472144,797139269498966034,12830811460716507443,21464667696267268,5837132410621287746,2540605583641346465,1595412262689321739,2896661348182134799,3693514713368503296,2886863436282348032,7642366675764065024,16795342480247816208,4759004083908576001,144399972846340864,219552651163885824,564062953931265,564075285374486,122747420835709236,72941601420280588,144400263176126466,564062432601344,1235393681389980709,564268508512515,1383730994116690725,564174891516417,2684989811478692148,4827861033525903362,4827861232616735276,154884905828876822,2060485042258688,5908728845699125330,4030810287112212,22799620518188370,7007144866224462177,2189041512667636064,3678033805761907553,4505803549576962,3650]

def w6_60 := unpackStates codebook 96 [564062393992198,564075285314070,183546015805210932,144453837690832387,72975715088605440,72920717512278018,1585269272205328386,875105711200355907,564268508512515,226587364858990885,144417777111924998,86694301435507712,565854475387429,146351882489703491,150381304879661824,4827861163897278720,5908739555972006402,401754951993393159,5908765944252224000,1536290484392036534,1051485305721344,6990055430804275281,2189069794444118430,792706109337045857,144417708393300531,8653103802792092672,1585356129393836291,5836681618353488615,128376778887672576,255603468142708227,120776954298304003,144452738179210499,144403273054295552,11823674155625165824,15786805552400958209,9157506900911588099,2666469629018310147,15858863305373450242,5050224040749695747,437171320795497996,144449453116359169,446982271627244544,637721911493121,708437679866435,1370823818544753444,3942853864587777,2666133182823037974,13331540003910649361,144449662949130498,446982271627244544,637721911493121,86412826458785317,144449512827912194,446982271627244544,72823967148147201,3746997094099189762,144403483460763965,162974021246333952,564076529123393,8607117349]

def w6_61 := unpackStates codebook 96 [622328682382343,432780030235247171,564312062034433,1383730994117871141,144398695444513281,86694301435507712,4827861189667062309,4827861391530525238,154884905828876822,2060485042258688,12272872004633258834,11067684386111490,5908738456460297810,2473039236949868932,7007144866224296192,2189143461270192574,1081482982864325473,11895695925340873728,3746997093339366145,144403419036254470,216595089073438754,144403419036254470,217458205701242894,216653363184550913,144403483460763952,4755803564457469184,266560109282721794,564076107268609,22799563341497893,3746997094968406294,3170925722722238726,73787125866299394,82190702896742956,144399858860561410,72823966814044180,3746997094099189762,144403483460763965,162974021246333952,564076529123393,111223297764569124,73813673021407494,2675982612198326274,1383730994116417542,144398695444513281,86694301435507712,4827861189667062309,4827861232616735343,5836667411708772955,1081500527837463296,5908840711042060800,1464232840715698192,5908806626183696896,1536290429401694222,0]

def w6_62 := unpackStates codebook 96 [9572352628163591,2549387450961166417,2544827776190473825,792706103464042065,7710726766143144499,72878942136440320,2666133182825627650,4755890266980090118,1441715941885149186,144463746174490112,442478671996269568,131191671764288001,446982271623476483,564075838833153,72501810376883809,2594075588787699714,2602624287328240020,82224095160303878,101615885755618306,2594075588787699714,18589859702767977,819936615765255179,5631703457136706,441074681714316339,603637051032065,432874588236874307,73748175390769665,144403267003416578,3746997093393966336,144424310310699521,434474377658040327,89235887589687809,564256917749762,446982271623334708,4827861004983468573,4827861232616735269,3747032283081605723,663293274498305,426962701451843,663224555021619,2666133182822715941,10674938500358735763,196228740731187207,564268508512541,1744018964306341925,564131941843457,2104306934495880500,603637051032065,622611344272451,2757047744773363267,527484170818224130,4593759673995776,5908745053530139218,1031887271169753127,0]

def w6_63 := unpackStates codebook 96 [634446801629545479,5836702852656222720,125644760158396672,6998137565071090529,4224542901813771,5836702509074410021,564075362133248,5836688215423300389,564075262125312,635517757292852,162692545866982437,564075267040512,2810882784747651380,611332793443584,89229264750117442,3746997093394546690,11107396623330705921,2666220039878804996,132913363645695549,564131941843457,2104306934496090420,603637051032065,685283507055683,146359579071100483,4827947861018034944,5908739213498516006,1176002476509364231,5719659534045696,1031887592414521170,6001134612206080,6998981949897318994,5839868124922601790,18577675989700899,210302489784890123,162692884431246849,564075362526464,4494873911699420452,3746997093391269669,432862494160060929,6989588825852871169,6989588825023718430,6989588825039184926,5836667320497874206,4686946489870660352,564501041336576,132614343698287457,48872030721]

def w6_64 := unpackStates codebook 96 [792634641831101446,3746997093418731045,551466654014441382,144400572345221633,3746997093316441088,78870168117248397,564056850432002,15579077019588213044,144488145856102657,12624715664034313216,144470330365303041,73181518259962368,564070741966850,15579077019588613940,73367335725039879,564057404080130,636617266109748,5836667320416678942,3746997093319455744,138542863179907820,564436884521473,74648483147022914,6989589104175415298,17077988485173887243,565948964667906,567527220361476931,4827861010557894658,145207290885177827,4918775226652902144,4827861007001124866,565854475387429,197106151010369603,4827861014886416386,4827861189667062360,145120429466583760,8017251770271286016,18105314936459821058,564806503367172,169803078269395523,13709801699281814272,5836667411708772866,13205398541012452096,565970439504387,184721252035329091,4827861033878224898,605019158217455,575971469662790979,4827861007856762882,144889532024750737,17312681401160057600,565034136633858,7377178012502086979,2189031241771260739,615394459075412547,280157761810223616,198811493558538752,0]

def w6_65 := unpackStates codebook 96 [324542851566470151,212040817481896448,5908839611530957312,5908732127054136019,5908725950891164565,5156710697271319,5908726659560769362,16524270443713005725,10111144150416097283,17388961148263596037,191493144390533121,191774619139789312,273965312337662464,5719659548004864,1071276513007954,1048186768824914,1072376024636242,751318629339218,2833327550736908626,140264698398659072,109865400933175808,5908779138396475904,121968825109446732,281845512276890112,282128088669749345,635097707438166528,5908746153048953344,5908724391818035585,5908725761912603268,5908727024632989916,14074311792068264020,11349160923103236,17388961258635550034,9606740967068663816,17605133905547100162,8886165030799802376,186145119606952448,411325100990550528,14438823707315032320,6992277543271358722,205301922165490887,15735862693510487393,6990076321013129474,926]

def w6_66 := unpackStates codebook 96 [9079259052198003719,6990055430804302945,122266800260975005,125644507799699041,6992302832605028449,6990421569333953440,16600583104756779437,6990135694635458817,6990025743621228976,698727552581173735,9102058234511998817,129849031857892433,261298252505264721,5139119130955601,4755912540645745986,6719933610805297228,117464132860527104,5715353389198788433,2752825337027169105,4755817708623243266,1095252120304812072,111504819956613226,184125316732617358,1379509208751735297,18298360272405505,12700995383845788965,3747066367942066689,72498657617773124,1459729577113944814,637721068053760,10980010877920579,566038051810341,1441770906140608804,82484610697802240,190052925618389475,3756283573917712964,145119329954964804,572875244921701120,4827861007688990722,564806503367222,2757047744773363267,5908728767051923458,527484118491070479,1069568]

def w6_67 := unpackStates codebook 96 [5631990632219655,1536290484392044370,5908760446698869248,6998981949897312498,5839868124922601790,18577749004144931,5836667410633864203,144905955979706880,564853498667264,4827861010337838113,18298360272388520,7025052820932039762,5872220464295797100,17677191766591943788,145121256553054210,564805411025920,162974020165383732,3674939510312075329,663228849979824,18298167877853473,4702321047934888770,180764109678592512,4684309788811601666,8814107699926414336,797154564453376,2833327394776000564,724586784437248,1441944847686834995,4837147482356069376,396952284979069650,204159519160222464,4703239053213123072,30190391366468352,1562689491274562,1569286564941891,2440099770242114,402812965373653826,412731377658642770,5867154017523711313,122249208073879978,1098696914722897,2441199281870146,1574784119385410,2377990764295793475,11408180974681530705,5]

def w6_68 := unpackStates codebook 96 [14426700674958343,1536290948248505938,5908760446695395840,6998981949897311660,4759004214353682750,6989589453169754837,10675575250724668195,7020093112962908162,213149667668943137,3693796131560243968,4755804324888772730,9530461761539408598,14226945329858674689,4755804251991769090,2377903370334634693,1594575328487746,213482564923525186,17744745494512550656,4765089891560390658,3674941407325325562,5635582063547498,280748418569343539,1322931716112896,7296394370286367499,4755903744557466112,5715351194470295808,281249624663133009,2597169616689236736,1445398349284835908,2594117645039445248,4755823480210657026,9818410149788909633,4698099008415137793,3674959741687431208,144403393636139028,154531016349909006,11050092194837248,1513211678215495957,11102780464958931347,444473177515558401,564268508512531,2377973171354730788,18295903584590101,3746997093609655574,144449529805931009,111206805295726608,144453837690835718,4505803970379790,564131095447062,131379]

def w6_69 := unpackStates codebook 96 [2594075589086675974,124171146693247416,564268508512531,5990913412916434980,72577745263002113,3746997093780422658,611616227992833,663293274502723,150381304876285251,4827861163897278720,5908726650970836738,4593761381384199,1031887433500726354,6001134489850368,22799620518204498,7377216565174935905,4759004214351558497,15646912544830065408,80261050527777025,1009409953330368002,3905746837003056128,3943240411647490,4576167629821492,14357586916675138,3957151810719314,1008535630623058,4827951511706142531,4755802891506159211,5836680580078502385,199075376346448384,192038501928747520,110428351060263680,109847808922043136,4755890267186021120,9515616731238891571,23734058354868225,5836667957421285970,6999545166409326848,130148140742238566,4755893848947929410,3605975996215329160,154260382103568460,12772771554412990479,30120026146406401,1595400236753486101,5136]

def w6_70 := unpackStates codebook 96 [14426701295584263,1183041680764973891,431292026864128,4755872958228205619,3674993457782325640,2594207745682977601,1157145918659630096,72907524948754452,507499666668060674,564062438556337,12827940597218346261,2189030902485681410,144399983666382087,504405361634383104,1585269272203315257,3392899377877157156,5045463146827940613,72915372021514499,564062637588482,446982271625265957,564131941843457,2104306934495809588,144882652359426561,156573754366182144,3909968910210712320,22799482076987394,4224611436865091,1464232898944042834,5908738456462774784,2473039236949869986,7809526370085654784,6992298435011486049,4786289613303865635,2243918578798758656,4505803549573633,82190701806617365,217583326783869954,217584194367259137,252771278107181569,134834210459419397,226305889882278917,217659644074525185,72907671514120705,144399983852257282,564063289808384,17088064369734141477,219591163798160132,144400035222651393,3746997093391344896,144428772228202771,4827861011291780096,4827861189667062309,622611344263151,2757047744773363267,527484170818224130,5908745053531034112,39]

def w6_71 := unpackStates codebook 96 [3942853042850567,5908746153041961298,6990388582272794658,6999545312440115489,6940341012504054188,2594089887486115906,72963681814577665,564075286560770,264874550490169636,277259449163383557,513798485158462213,564075285512610,73749832627519795,72907523472359426,380611373186482178,217619833905348867,72907718758760961,72904192306839554,564063526780930,2666133182772333605,220998538681713420,72500710729581057,3746997093394546690,73179319236690195,3746997093780422658,611616227992833,587426972186179,162974020747329617,4593759703662607,1031887433500726354,6001134543720960,117481719275201106,5719891902302593377,5839868036040957537,5858990707670270543,144436245722968843,564075286560784,253052601468322084,253335175654605573,162692545749517061,3891394873093588736,201261205455765506,5204480015995044613,370445258640655109,217631928533254403,216889685539029505,144400262855918081,564062464058624,1235393681389980709,115408197900173571,564076107268609,287443125859849012,564174891516417,2684989811475808564,17312681401874841602,519]

def w6_72 := unpackStates codebook 96 [622327926962695,2757047744773363267,27305198787624962,12056699183864745810,5719659761500162,8093531541843486546,5836702852656222720,6999545166409326848,792706150788981022,1153485708691702323,2594075588784493824,361047762790515201,265157124760404227,9873860738131493637,504410863453799682,1972528205858459,504967220699563527,144399983126906624,195349142602973191,78816450927788291,504410863457009666,564152594924773,504967220699521799,72904999763969792,564152597020674,19511933732520244,222365263041925714,182966431560892678,9729745550055637765,504410863453799683,1972528205857460,504967220699442183,23651603232003584,72907532347572305,217587458559182594,361281958766379521,3396847715643162883,13115913679159820547,1730267363804250882,6476128654983681,527484185040930130,1972528256062976,158751916965560613,217583133527123719,361325939231490561,380843340188483843,118242580080230659,77409011619725571,505014491646263852,5983542395941632,504967220699447815,34629127323719168,72907527750615121,217587501508855554,361101638859424257,373524990794006787,144453837690836995,5156710697271319,1585378150697666386,82472198274614787,361024673598670594,183247906537603331,16503159389620863749,504410863453799682,1513217179984790837,4764352108550029571,144399983750610965,1972528206905351]

def w6_73 := unpackStates codebook 96 [792641239605520647,507499474059269442,1972528205857187,10331539050263020309,144399974036473601,504967221556412423,504967220648613376,504967220658181632,1972528209925632,1585274774022748182,2594075588734747318,218067330842886403,72907426684207617,144399990512746498,156501199477544448,1972811624497664,18577696355490642,144436245722968843,144399990529523728,564062463071488,1972528205761558,218072832696003635,216962325952266753,218075031719576065,218076126936236545,72907430979174913,144399990646964226,144417566685926912,505039775867155200,4755890267007570432,82190757660920576,72909462498709506,144399990680518658,564062463726848,1972528205781782,5908742510926331670,278121466552254471,235900219856912643,1657888935675822360,5908742854511251968,1315614056619573255,144398372508014080,86694301435180032,78866921457452802,564152831901698,14484461508601446708,72495423004213505,564056263229442,144453837690837044,5156710697271319,442760646547736402,504967431068975384,4827861231511020800,505025486762544642,11895695525992870912,3746997093332484865,216595089068589569,144453837690831306,144399968920535047,144399981218234375,144399969390297095,144423065040060423,1739796861146969088,2666133461894573057,3170856294612205843,4755808912530212610,504967222646931477,135270028616960]

def w6_74 := unpackStates codebook 96 [1585274774030451974,3746997093316559633,1657888931380855064,5908798929606084449,5478421139121373202,2666138684591842560,118806779752022529,119088104521990403,131191528520548611,228863345439146243,504967362349826561,2023805173853217024,144436245588738307,3674960669337255943,144400430108704789,6989594326869475335,504967340926304655,1972528186729728,2666138684591543077,3108891147867586970,144424309757510145,1972529449467911,86694301435179045,144398772502267650,504967214359969799,2666138684595447040,442760168464253439,1657888935675822360,5908742854511251968,504967240616312839,1972528214844672,5836672822260570917,4827882994117911552,22799504554071810,108440433826268995,278700909125579520,17376295085172457985,2666220041002942724,527484205173638300,144399472581955840,504967240683421703,564152570291456,94897749199290676,23651604087441154,144423059001245777,112067722694701824,564268508512541,1739796839655380260,73365136701784339,3746997093780422658,611616227992833,587426972186179,162974020747329617,527484125722050575,750219118531072,9678798718052078674,6001134704656385,147404650066]

def w6_75 := unpackStates codebook 96 [6989588825400083718,2549320781255303457,4759004214351740001,9305844269492407040,2666220040415740162,22799533276725706,13269011885724070436,286300733362536705,72542637580026369,2666138685698736684,162974020843667928,659712666566663,5069036366998595,1379508939275634514,257060321049623553,3189392971179163650,4995055035529494530,5908730759880004096,1315614570802315945,2666133182788543488,2099803356359885273,5908829395431653889,2060485097816133,1972747204626243,1972528181486878,144398562048873794,504967220282327047,1972528187450624,1531786853357783333,4759004083992539904,2669316264944599061,158470441986490757,17077971950596325383,144882870530802178,1972535590912007,16371710575497088820,145206126949368321,1972540523413511,4914553123466552116,504968011761846018,4995055035527541760,3747002938742166016,190334258978621417,504974810695075586,3747002595189470208,168942160748610449,5139117471039506,19511933732531252,10903777679257899602,5139118762885123,10535045458424942644,144647575042458115,3747002597009260551,1507894]

def w6_76 := unpackStates codebook 96 [19424204361499911,6571877787680903762,504969119863408386,3747002595189601280,5908798929601233430,6546492354592786,522980585145124162,4755824579722625536,3746996570411762049,267739877574050434,504969128453342978,3747002595186586624,2060485948211951,19511933732529716,1315614072586113618,190615781082874624,3747002938741200386,527484119039476206,3747002595186652160,527484122663355072,830139896706048,18244926546580080466,4972540169258276100,3747002870021968384,527484122327810533,1514614869700592128,5908724480671953920,2189030900795310087,5983672754767682,17222385099975398451,4827861718199699201,505497460098400708,13998032096909738752,1979731939428098,212024324859880515,4995055035747598343,5156709594452480,4827866953513174866,505411698191434451,212305799794541056,4827866533936168967,19447349923742851,819936638598648402,2833327202844545106,140264698449580544,5908746153042530816,2473039507532809116,34711582168994304,68586892755025]

def w6_77 := unpackStates codebook 96 [2522041088701826311,5837104239014387297,22799503221474059,1176002483923919201,5908794531554546176,3698018268155609127,5908746153042530816,2473039318554248173,6989675682216301056,6998137675563557153,4755805150391259403,212868893033628403,505199492452122640,268036897547243776,5633675368816896,5836672821979447377,6989588392314822912,4593759699485470,17461018874148295762,6001134704656385,1074575047755602,5836671376215253586,6999545166409326848,6989589534774878494,746599586095395,2423675815171922,5908724847084596050,14074311796900102160,11912583975779041282,14794887737312935944,1464232844289245187,274246787330036224,625809033241711104,259891563519889920,274809737286996480,18386033484452352,10687605034583090514,11264065642087710722,11336123249480302597,5]

def w6_78 := unpackStates codebook 96 [628541328183198983,268617287768101376,25985857836438016,1031887592414524242,109302450945610240,5908746153048953344,5908724391818035585,5908725761912603268,5908727024632989917,27395849710534774,1272487140891730,5908724396113024082,2905385196314428611,5908760446698869248,5908725482739729095,5908732560845832919,7024315170247672764,646356706561249792,800796660421120,727129373867090,1053684326972754,9899193803830035026,6990369890597691657,205301922165490081,15735862693510487393,6990076321013129474,17177129619755697054,14799111681801806083,11484529111132692737,14438927850083868931,213746599667654916,6998137544166690657,140562676850950630,137184972986452833,13790314191426539105,5837154747801624833,14794608081910911358,105901037080833]

def w6_79 := unpackStates codebook 96 [344533076682147078,191194097511386961,624102591280202240,404270634417996288,8089028387542549248,13421302282043064711,11619850026456580100,11691907620511285253,13493347471476260869,22804683265540100,9102058234512258897,129849031857892433,4778127203781161553,4755807405248349163,4755807413838284196,4755810922826565845,4755810931416500439,4755806413110905049,4755802861172949677,6071697230538998151,1311392008470986875,5983542517563431,3674974962797610818,4758897599874884871,1532080393103278156,9314019075359244673,9643818051829761,1534657648478466827,18577359962649344,1527576793316012811,18577749002158765,5858990707675562409,1103029392851467,108423941171524107,2597169616672459520,2666154352615821078,2884347754308764198,4990551436115977216,5139117408403968,1531787305403025218,110129283686547968,2884330162122732288,2888270939972322048,1527564790582420480,1972528676670208]

def w6_80 := unpackStates codebook 96 [1513232573149414662,5983542395928875,438256568836888853,3170836662280388888,82472198278938626,1513302185961457410,1735293300174291340,510596797460120065,2748603238045646864,14363208159806722,1172399353362842148,1153752954444136960,1154947904806466304,2522031472256434688,4755824579722612787,3674938976373834113,792656693484852531,1167276797256991253,504967221555363861,72975712018317824,8648600225713227522,128359186567397635,118226087623917827,144436245504787971,144403274182098964,78865783123804167,2666138684594847746,144453837690836998,564152646303751,5983542395928868,5913177929928966,1972529178808583,438256568836884005,432368937440051713,5554627220506482947,1742916145654137094,1972528759177729,144400730738922818,144403266750775317,1972529179983879,72493026781435202,78852577256539906,611333081202690,73181449540796995,504967215668592642,2666138684593349888,156557261773350145,3747002596052959239,504990520813486683,3747018263184753152,3747002938745487910,1995901367684866,5139118510178385,5908740655490467651,140264699015069716,426962699833856,14074312147639211346,34711582664687620,81]

def w6_81 := unpackStates codebook 63 [2377908308440122119,2189143461270208097,31597771859495777,4755802861172954434,2597169701159174535,1585290442046902018,1972528198058380,1513231473638113361,1735293261519585934,4900229849883607553,505040879656896258,505006949064327680,3674959316603117824,4703167748711126292,9440147352431575808,3674959385806767876,14714104687829718085,3674959364331934723,4702321047934888711,110410900374504192,1543383372460278272,5983544158728960,430192514400578,199689122834891059,9818410149517538048,1516305790072520705,1518895049759723266,360295675379385600,77428708373239814,4755808912530211372,4511304816853013,1167277090303643202,73746534330728469,1445695063141123842,21]

def w7_0 := unpackStates codebook 96 [564062434128391,9729758031202290545,8142510329654739970,72907533754042142,289285937973755906,521978851669115653,564062434100129,361460061883081073,361478840066900227,380558665343697155,72907675440120067,361449065575612418,361468944462250243,380558665343697155,72907675440120067,361460061899849730,361479939578528003,370425566182113539,72907675440120067,361449065592389634,361495332741316867,361460148369228035,217584649533260035,297239349362164225,291070414719877893,1657431315533857541,2666133182772225028,5341277954188051205,3609353634967651588,27303081347843332,564062434101783,72907533925613665,217584735818379522,564063222366721,564062434114327,564062434114583,564062434101271,294704309222966565,5198842828452726073,370462850826699525,217631997252731139,564063222366721,3819054687383323942,221016130867757836,144430761687122433,1388234593744077824,564175159951873,2689493411105997124,3914472510448664578,27303081705406466,4224680156341843,1468736498839848802,7061660029789102592,8142614779490598933,4499414273754202843,7809535809307091825,23081116969731922,80840493172409099,2666148580199497730,2666469629018310147,2833327201506754562,564062437578240,5908730416298394902,361428171935383573,131331]

def w7_1 := unpackStates codebook 96 [72907533924296712,144399983130836994,217584808489388032,217584813127762433,219555996958196225,564063222366721,72907534947751944,72907534546436098,72907534697431042,144399983130836994,217584872915011584,217584598379397633,305144165149180417,361438059385914117,302385523207569667,291070414719877893,1585373721495929605,31808875737187341,564062434109975,564062434114327,564062434114583,564062434101271,294704309222966565,2604769443087320392,373559075570516741,208860093486334211,72979212415402243,564062554750978,231090964486361397,73821210722501089,4899918598220546050,210826149125816605,3193896569951944706,1608629501402742786,605087883919362,7061652333206110803,11085276573204496,2477542836845678178,2409711396389413120,8152484263468577393,527485971999715614,4224611621294592,433230671356494132,5631703724851713,5908730416298394902,361428179350913045,361438061248250115,289287041185874179,230809489509664261,302305868878184961,291070414719877893,1657431315533857541,3746997093341594884,291100135860076803,1585373721495929605,31808875737187341,564062434109975,564062434114327,564062434114583,564062434101271,294704309222966565,5198842828452726091,370462850826699525,217631997252731139,72963613731586561,564063527829506,1239897281017351221,564337227989251]

def w7_2 := unpackStates codebook 96 [144403273091396104,2108810534124209152,144883752139489793,156591346552230656,150398897065710336,5980782668772565248,1180506084033433346,7061687517578551808,9677901706428430,8151921057569243233,8151076772627116350,1031887296068083979,4224611621294592,4030809895993652,226587364859000869,1441716153562038534,564062438757888,5908730416298394902,361428174921728021,361438061248250115,361499666363318531,4827965453202687491,433230672446882305,262062000769597953,4827861004178359556,361428206797980161,27303558112149763,564062434109975,72907534697431137,361479939584753666,582935093379727619,27303081347843332,22799481720472869,564062437245975,144399984272736353,72907671782580480,217631997258956802,18015847667434783233,3819159136671695617,3819159136671695686,3819159136671695628,3819159136671695633,27303081347748611,4900023047240615492,2108810942128193811,653111534289409,6989588979637289041,5980886957812372224,1627390518]

def w7_3 := unpackStates codebook 96 [150308750044170760,6989588985303556352,2078077228307200,2837830802740351074,7061667726368858624,8142967107972300834,8164869046483710241,4312625534693662,1464232898944042834,5908738456462774784,6989675682696658965,2549387450961166753,5715361913859297121,4755838942086890051,4755818807299407887,564075287609360,4755823205345919057,144399983936143380,144399983431405824,5983542636052487,72907533924347655,72907534075195650,217584562208243714,167196552778099713,361415794376069376,5908829363773964547,288724091237629954,27303082236904197,969124943243510354,31809288020362500,144399983130837089,361460105536884992,304861590929408259,4329648577128235781,1585391322255262980,31808875737187336,1585373730069218596,31808875737201156,31808875737204773,31808875737195557,31808875737198373,8143072188678538533,31808875741459456,8606911540]

def w7_4 := unpackStates codebook 96 [144400013211208968,31808875737986048,31808875713397556,1387953595525170755,144428836659986945,8143073889464025201,3193615571126407680,31809104695554306,27303558112155217,6990238633970247250,31823581661954543,31824681173583713,31849969941025889,31830178731724385,2409707692239168097,824473678060273265,2189069794444124513,4758986538938927969,1153485773121588994,6990150696966553697,1513316213357359872,1513316136031290682,5836771799798448901,361460547935297813,361422764973883651,72907675440120067,72907718458277890,564062436261890,144399983133272584,144399983133333248,144399983129925376,1657326866241234176,2738190776810162180,230809489509647652,72907719027196417,144400262321537026,3819054687379535104,3099379242710926097,564076375704065,80295135186850628,565024443858946,611684947469651,587495691662931]

def w7_5 := unpackStates codebook 96 [6193561968323079,127229244978898515,7061652333206135296,11085276573204496,2477542836845678178,8142614778976559616,2553891119309063070,4830955377664269937,564235021061890,235916712682324276,144403273627992577,23081034023252992,564063524689441,1536290452985152293,144399983131101184,144400120507596807,72907611020787719,504967220967769858,72907533754238976,187752607186429698,6989603122960336132,113161736982512384,1657326866241225787,2666133182772216840,361439158897541893,72959193606325009,217584813732265986,217584589789463041,144399983683043841,144399984270513920,564062436206080,2738190776810155814,5058949765027545861,72915440740991235,1239897281021542402,73749970066473219,4899918598220546050,154531153783685405,3193896569370071808,1608629501402742786,605087883919362,4329876836450899,1468736498839848802,7061660029789102592,269197830451757077,120032728522449152,824473678060273265,162986107519216225,3746997093612650511,72975845161959937,564075287609346,217604346588823860,504967431068975379,289256254861562368,60163162885]

def w7_6 := unpackStates codebook 96 [144399983129634055,144399983135819776,72907611021836295,217584928840222466,564337227989254,14557885804082234149,4224328019543042,16143152928771997793,4224328019543042,15278461800316862561,9572352577045507,72907534763556961,144453839284604930,4505802998349840,576478353098539089,144399983133327795,144399983129925376,1657326866241234176,4827861004346131716,361422924021760513,72907675440120067,72907825832460290,144399983668756482,564062436926976,564062397007142,879609310827726389,72920938299130115,564075288657922,1388234593743779908,564175159951873,156591346552209732,150398897065710336,5980782668772565248,7061647455766449922,5737251948593159,1540794084287850338,9677901413507584,8143015487038619745,6992807221983932734,156573801580200397,144453837909017344,564075287609360,217604346588823860,1972811623181313,361418083593622866,576567405501874435,1972528205857878,504967220700774497,72907533738838016,12684388360454668837,4505802996253698,576478353099587681,159315949298909946,289040750581273088,27303158673900293,578712638050075429,2738190776810162180,3397402977504527652,9152763599175877381,72979212415402243,564062554750978,231090964486361397,144488214575579398,0]

def w7_7 := unpackStates codebook 96 [144417566742546440,91197901062882304,5980782883520905765,5980782737492017708,154902498283356694,5174301972124416,1468736498839848802,7061660029789102592,2477542751573508117,8160083963285627136,6998981997680816419,4830955377473507902,4505803818012418,86694301433987877,72907826132947970,144399983667707906,564062436922880,2666133182780212502,219591163798160198,144400035222651393,3746997093391344896,144417777111925075,86694301435507712,4827861378645623333,4827861232616735276,154884905828876822,5156709786075904,1464232898944042834,5908738456462774784,2473039151945089045,7007144866224296192,5139166222246179,2594089887486115906,73749832628437505,576482751145050114,587143554860096,217604346292076641,162692884431246849,144399983134050048,144399983416799488,217584838631317760,217603398961201665,303719348403438081,1521777968945365765,512954060228330245,8142510329654740014,72907606905082379,190906370]

def w7_8 := unpackStates codebook 96 [507499387354951174,1585269272203311364,3753187348066796875,376637708128289541,361047831508812035,3747101542868713731,361323808928301569,1657431315735249155,5631702903095945,5631702905192545,1441715943192626711,1441715943729291520,144399983126910720,5188881343288770599,370462850826699525,219556142601339139,564063222366721,144399984270435095,564062436926976,3746997093341922598,370500332972802307,217631997252731139,216674181528420865,144400263124353537,3819054687379535104,433248263307592465,564132210278913,16213314900334812484,5980782664477573635,5980782737492017708,154902498283356694,2078077228307200,11196511711139991650,2837830731561041923,7061667726368858624,8142997894297878562,8151076772624888097,4830955377501495563,564076107271938,433230671356494132,5631703724851713,1009370378964994583,217584035738706176,12976841267905757697,4827861004178359554,5045443008078545409,144400184925880579,72907671204271872,144399983853305858,564174069769728,373556975298019651,144400184925880579,144399968634217984,3819054687383336192,221016130867757836,72597468021260801,4899918598002442242,144428840947679507,3193896569946588160,1608629501402742786,605087883919362,8117489173075]

def w7_9 := unpackStates codebook 96 [1153485567043044360,1048255489401344,7061687517577465954,9677901706428430,4499414274056192097,9106572501989794673,4827861159603011666,4505803818012418,86694301433987877,5908744711056654885,72907528154316839,265737668409696770,27303240278278917,611332810688791,156501200068411986,361023642253017600,653109943992579,1513773537230513175,278102976797630720,72979212415402243,564062554750978,231090964486361397,73821210722501119,4899918598220546050,124694806252355869,3193896569951944706,1608629501402742786,605087883919362,7061652333206110803,274264379797667856,7061687517583860224,9677901706428430,2553891119309062241,4494910603779972721,162986107519133010,2666148580199497743,144453837690832387,188613664902873108,27303081700033285,217582953390146130,208597299218088449,1602842762238034693,2193534502113051957,1593817970797249316,824440215392421161,564062954651730,16574678240111758177,231976062773428994,72904192842269185,2]

def w7_10 := unpackStates codebook 96 [144399972526523399,2666133182776288512,10098759223031824840,230809489509664259,72905103375335937,144399968636305410,144400262299854336,9161729025562063872,217259258515947779,72915514392838657,564062638637058,1388234593744061237,144398695712948737,91197901062882304,5980782694542344741,622680063738576,2761551413120210515,531987770446643202,1070245721694720,17465522474044101730,6018726891749377,8151921046958645858,2193573461805199678,1081500575051418481,8945837778571179008,221016130867757836,144428562663866881,1228398579840795392,564337227989251,451485871253750581,564153685115393,80295135186850628,5980782663106297858,5980782737492017708,154902498283356694,2078077228307200,7061647146528804962,109882993717411860,7061667726368858624,4499414271941214242,8151076772620910193,622611528700427,144403483461616195,162974021011452928,118542746877296656,2738295226639712515,6989602023448707456,154530874639328768,216684218229608960,3541518573586678273,653109943337219,36438324]

def w7_11 := unpackStates codebook 96 [2738190777581896710,451485871254602513,144398691417981441,2108810534124209152,603637319467521,685352226532435,587495691662931,167477620375748705,4611351890755599,7061666626856469346,4048403094962215,27303220413994338,2193573462792020337,5499491497527020401,4224611621294592,144453837690832436,118824371942981648,5908829363772981507,144399968686637058,72904021045768448,72951656952692738,564269019103234,564062822145633,144452785395600241,226599451988025600,72586682469318943,564056229675010,3113113251026672180,144403591724007937,85625567558320896,564057706070018,4827861003960159029,564312330469889,447263746600075060,72577955095773459,4899918598388318210,611684947469569,663361993979475,2761551413120210515,531987770446643202,7061662228816814592,4048402474205204,7061667726368015458,4499414271941214242,824473679184339825,16502389145682]

def w7_12 := unpackStates codebook 96 [144400571523466248,72493228282150933,111803841497794306,564337227989267,123906164390959156,77407513565200897,15579077019592491010,144488145856102657,564057401931008,2666487221204360516,3914472510448664578,5980782515937542146,154902498283356694,258220306035004160,7061662228810260992,4048402474205204,2477543107428619618,8160083963285627136,824473677515419939,3747011392361398354,80278642512429529,5980782664477573700,611684947461009,159406096317015123,5980886957810930432,7061660718373798438,1180506084033430227,7061687517578551808,26284925332357134,8151921046958645858,6992807221983932734,23081348899954979,2161817981343122187,6989588915208425781,13417349537736053248,17020265660955099393,17020297546792304898,663194013368713473,6989675731261325825,18308384726073867,566166904114001,196824676033542723,4827861010557894658,145207290885177827,0]

def w7_13 := unpackStates codebook 96 [2666873154097710088,163329153810169858,2685271286438642432,566043722383916,663361993979475,2761551413120210515,7061648493543358466,4611351890755599,1036391033396532322,7061682020020478464,8151921046958637701,181957210516189502,190350798785481585,611340213551106,566872382636626,202710653801224259,13642247705736708098,6989588916584055298,15132748957419459328,2078077234577410,2837830802740351074,7061667726368858624,8142614780983771170,8151076772624888097,4830955377664262630,3892115323733803728,136307556045946882,3910250386921029634,565962118005339,2761551413120210515,7061648489248391170,4611351890755599,1036391033396532322,7061682020020478464,8151921046958637717,140580388939723070,169803125485603697,13710083174258524928,167196552778094082,6989588831474697216,27303081393214208,33734483]

def w7_14 := unpackStates codebook 96 [197901102229029895,27303081373881088,167478027754808915,4611351890755599,1036391033396532322,6989624425982550528,4499414271962738944,1103957439129133937,5908740655483933184,4030810287112212,22799620518188370,7007144866224384353,180780651201323299,4827861015523950594,144836755466617535,5908725073391338496,7061660717623279618,4611351890755653,2837830996013880418,7061660029789889024,9677902025195541,2553891119309062241,23093459521969777,6989603122987746315,6989604222487380992,6989609720056202240,6989608620547654656,2409707284237665024,4845434493944918083,1964452830702076389,2189031242281844738,127316849459135043,203315093203800576,280439236803580416,27303137214812928,7061652333212077907,1468736498839847831,726098583708160,1861365010018]

def w7_15 := unpackStates codebook 96 [1517433802816029704,14443325896567972352,8152484263470657794,15227233746736083230,17461018720658915330,27303103197020162,527765660017640786,11085276573204496,7061660029786649186,9677902763393045,8151921046958668642,8145728726590779710,7733243525572198799,27303141493003008,191792211324047443,7061687517578551808,1540794084287841210,782173676397056,8151921056847822945,5911943311415013694,5908725749027701416,5908725641653519017,5633452296635341,7061648171722801249,1036391033396528026,431429466284544,6989589750059377250,4499414271982727424,11047905416363189105,11119950446277558275,11192008039963164675,15011060524342444035,6989629514096771075,5980891708014023168,7061660029786649127,2477542836845674884,8142614778956046848,152223772961]

def w7_16 := unpackStates codebook 96 [10979727460598792,10687606959249256734,13425793447505297410,6652661081104842755,5908779138396782606,7061645882404569164,9677902763393045,2409707692231923042,824473678060273265,5908724572206780017,6989610193852039556,9539186967184757504,2477542756925440002,8142614778961420800,2553891119309063069,423664355974769,708437675706194,1104261861787218,5980781990150952018,11349160649302641,709332421336402,6989589462296591202,8152484263470657792,14362544083384889630,15515463677071458306,8886165030799802370,186145119606952448,6989675682183664128,117481729867973033,11340348469354344033,6990389681841987843,260752488534180571,4499414205033709153,8171342970944200561,16677123475131232542,6990093913179185409,1019733656797618]

def w7_17 := unpackStates codebook 96 [4467573033720415240,16605086771821637923,11484462240360001793,2549424833825759491,8151076633142453873,6990095081574302195,2189118171958960486,17541804800029615729,16600551623211315457,6990135694635458817,8143044073806065931,112415175842267598,13790305519887574881,7805158515596415233,5839868124922585426,122249208073879978,5839868124922592850,2184895978725921376,792723696150070027,523262060121844290,1460022799098907392,11051193069603584,792649215347802635,4827961338774951235,5837132410621984802,810175190730408353,801168284334105426,137184972986452817,2540595061268270689,3185170900918285323,4224556474568450,4294692669888052,11349159273702964,158751951323047220,29853127969538801,5908726659560769362,11067684386111504,169042]

def w7_18 := unpackStates codebook 96 [3957150988960775,5908746153041703250,6990369890575122466,6998137675563557153,2161765492298629643,2597169893584015155,144444096671514911,3746997093609645312,2666146724754489857,80261050561331475,1153525141406224386,3905746845592990720,4505894012325890,4505962731802690,1153486577146540882,523262050676388864,4827876401069883408,749119606007824,13425793608024331346,6001134704656387,5836668172169650770,4494910603632992512,3693527156146643809,4559825045177088,4041136309606163467,72975776441565443,144403274183081986,870883663875748864,73803618536468483,2594095384208080898,4396376447430820102,564076107268609,73786026652467508,144403590886588418,10026420154020144128,89267150069499393,564131172515842,2104306934495697204,603637051032065,622611344272451,587426972195651,162974020747329617,30207982584332303,2833327202844545106,426962699833856,22799620518188370,7377216565174935905,190914145]

def w7_19 := unpackStates codebook 96 [3678033525073970182,1441716012448747266,4827861291640890624,637721643062274,2377990763540784436,159372011758562356,4755823205698240532,5908744710573522964,5631710372036673,1443195873211122228,5647379490095616,11030515054952028227,2833327131043430403,5908746153042530816,15587521407687328136,6990389681784422402,6998137675563557153,2377943771972190731,792655743693195330,1370806226661605924,4505803549573633,1445657684056477250,564062437574144,432347767596468998,4181029312666993972,380561865127822085,226587364858986952,504426600197456385,564062377477412,1536290452985152293,144399983110784768,144399983851274261,14412932779896602631,118242579996279553,1370015771954118915,611333632426497,1585290510766375491,86694301435167500,15066229694984619778,1231171638360343297,6001134581973251,5908730416298590998,1513773539531227157,1972528181159168,2666133183126569041,505039775534416147,144428707804959232,2666453136667967495,3185170928027830018,3905746868407109378,1599903859193415426,522980598298445570,4972578943351996928,3747018331904233984,1081484035479437969,357695495]

def w7_20 := unpackStates codebook 49 [1995622211323143,5139118510178385,5908745053531014979,1031887272981692455,5908815422275539456,6989675684189831202,6998137675563557153,5928854485950731,5954143228597315,6034407577423427,5908724365029212241,5908725761912603268,22799485315973154,7007144866224512353,108440482675056931,5967049629581824,1531786853575959563,3674954918218765568,144403273107903760,144419753153396743,23176499172359]

def w8_0 := unpackStates codebook 48 [564062434107399,564062434118151,564062434112007,564062434101767,72907533924565073,217584735549939970,217584808564359681,217584812859326977,217584589521027585,144399983414608385,144399984270509824,564062436201984,1585269272203308822,875105711200355845,72920869579653379,564075287609346,80277543000806196,4827861158498402306,4827861232616735276,154884905828876822,2060485042258688,2833327202844545106,5908746153042530816,4494910603593318434,18589860212319073,144436245722968843,564075286560784,217586754402779428,23373212484097]

def w9_0 := unpackStates codebook 1 [2203368883206]

def stateIndex : Nat → StateIndex
  | 3 => .block w3_0
  | 4 => .branch [412341297, 520353852] (.branch [77070336, 418633650, 520353852, 538181568] (.block w4_0) (.branch [77292577, 452450235, 520353852, 939786176] (.block w4_1) (.block w4_2))) (.branch [436457528, 486270771] (.block w4_3) (.branch [452450235, 486270771, 529791036] (.block w4_4) (.block w4_5)))
  | 5 => .branch [77292577, 415467056, 450352825] (.branch [77268000, 417564466, 520353852, 537132992, 844617641] (.branch [68157440] (.branch [1201825, 77223585] (.branch [262143, 77292577, 418633659] (.block w5_0) (.block w5_1)) (.branch [5658240] (.block w5_2) (.branch [34755625] (.block w5_3) (.block w5_4)))) (.branch [77070336, 417564466, 452450235, 520353852] (.branch [77070336, 307648169, 417562624] (.block w5_5) (.branch [77070336, 307648169, 452450235] (.block w5_6) (.block w5_7))) (.branch [77070369, 307648169, 417564466, 520353792, 1073479680] (.block w5_8) (.branch [77218849, 307648169] (.block w5_9) (.block w5_10))))) (.branch [77292577, 307648169, 417563442] (.branch [77292577, 273831585, 417564466, 520353852] (.branch [77291553, 417564466] (.block w5_11) (.block w5_12)) (.branch [77292577, 307646464, 417564466, 520353852, 537132992] (.block w5_13) (.branch [77292577, 307648161] (.block w5_14) (.block w5_15)))) (.branch [77292577, 307648169, 486246194, 528742460] (.branch [77292577, 307648169, 417564466, 520353840] (.block w5_16) (.branch [77292577, 307648169, 417564466, 537132032] (.block w5_17) (.block w5_18))) (.branch [77292577, 307746729, 484697906] (.block w5_19) (.branch [77292577, 402882608, 450352825] (.block w5_20) (.block w5_21)))))) (.branch [77332479, 417564466, 520353852] (.branch [77292577, 418633651, 520353852, 537132992, 920649705] (.branch [77292577, 417564466, 452449977] (.branch [77292577, 417564448, 452450235] (.block w5_22) (.block w5_23)) (.branch [77292577, 417564466, 520343608, 536336315] (.block w5_24) (.branch [77292577, 417570814] (.block w5_25) (.block w5_26)))) (.branch [77293539, 307648491] (.branch [77292577, 452450235, 484442112] (.block w5_27) (.branch [77292577, 452450235, 520353852, 537132992, 1023148001] (.block w5_28) (.block w5_29))) (.branch [77325345, 307746473] (.block w5_30) (.branch [77331489, 307648169] (.block w5_31) (.block w5_32))))) (.branch [307648169, 417564466, 520353852, 614203361, 681836498] (.branch [307648169, 417564466, 479723520, 520353852, 537132992] (.branch [307648169, 345732769] (.block w5_33) (.block w5_34)) (.branch [307648169, 417564466, 520353852, 537131008, 614202401] (.block w5_35) (.branch [307648169, 417564466, 520353852, 537132992, 614203361, 1056702464] (.block w5_36) (.block w5_37)))) (.branch [417564466, 452450235, 520353852, 537122688, 614203361] (.branch [307648169, 479978545, 520353852, 537132992, 1005035518] (.block w5_38) (.branch [411272240] (.block w5_39) (.block w5_40))) (.branch [418381824] (.block w5_41) (.branch [452450235, 479978545, 520353852, 537132992, 1073479680, 1073709104] (.block w5_42) (.block w5_43))))))
  | 6 => .branch [77292577, 307648169, 417564466, 417585074] (.branch [76095488, 77292577, 417564466] (.branch [262080, 77292577, 417564466, 452450235, 520353852, 1073479680] (.branch [231168, 77292577, 307648169, 417564466, 520353852, 537132992] (.branch [153216] (.branch [39902, 77292577] (.block w6_0) (.block w6_1)) (.branch [153216, 77297313, 307648169] (.block w6_2) (.branch [222208, 77292577, 307746729] (.block w6_3) (.block w6_4)))) (.branch [260096, 77292544, 307648169, 417564466, 520353852, 1073479680] (.branch [251776, 77292577, 307746729] (.block w6_5) (.block w6_6)) (.branch [260096, 77292577, 307648169, 418629427, 520353852, 1073479680] (.block w6_7) (.branch [260096, 307648169, 417564466, 537132992] (.block w6_8) (.block w6_9))))) (.branch [6292226] (.branch [1048576, 77070336] (.branch [262143, 77292577, 307648169, 520353852, 537132992, 954435378, 1073479680] (.block w6_10) (.block w6_11)) (.branch [1197089, 77292577, 417564466, 520353852, 537132992, 1073631272] (.block w6_12) (.branch [1201825, 77297313] (.block w6_13) (.block w6_14)))) (.branch [10109985] (.branch [8586272, 307648169, 417564466, 520353852, 537132992, 614203361] (.block w6_15) (.block w6_16)) (.branch [34885769, 77292577, 537132992] (.block w6_17) (.branch [67330080, 77292577, 417564466, 520353852, 537132992] (.block w6_18) (.block w6_19)))))) (.branch [77292577, 119275533] (.branch [77070336, 417564466, 452450235, 520353852, 537132992, 1057226748] (.branch [77070336, 307648169, 417564466, 486246194] (.branch [77070336, 303191081] (.block w6_20) (.block w6_21)) (.branch [77070336, 307648169, 417564466, 520353852, 537132992, 689998166] (.block w6_22) (.branch [77070336, 307648169, 417564466, 520353852, 537132992, 1073479680, 1073741810] (.block w6_23) (.block w6_24)))) (.branch [77223552, 307648169] (.branch [77071393, 307648169, 417564466, 520353852, 1073479680] (.block w6_25) (.block w6_26)) (.branch [77291552, 307648169, 402882608] (.block w6_27) (.branch [77292544, 307648169, 417564466, 520353852, 537132992, 656177357] (.block w6_28) (.block w6_29))))) (.branch [77292577, 307646504, 417564466, 520353852, 537132992, 1073479680, 1073741820] (.branch [77292577, 302141480, 307648169, 417564466, 520353792] (.branch [77292577, 272762400, 307648169, 417564466, 520353792, 1073479680] (.block w6_30) (.block w6_31)) (.branch [77292577, 303191081, 417564466, 520353852, 536608575] (.block w6_32) (.branch [77292577, 307494912, 417564466, 520353852, 537132992] (.block w6_33) (.block w6_34)))) (.branch [77292577, 307648169, 402915327] (.branch [77292577, 307648161, 417564466, 520353852, 537132992, 1073479680] (.block w6_35) (.branch [77292577, 307648169, 383743657, 417564466, 537132992] (.block w6_36) (.block w6_37))) (.branch [77292577, 307648169, 417333248, 436457528] (.block w6_38) (.branch [77292577, 307648169, 417562672, 520353852, 537132992, 1073479680, 1073741760] (.block w6_39) (.block w6_40))))))) (.branch [77292577, 402882608, 441964217, 520353852] (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 989331451] (.branch [77292577, 307648169, 417564466, 520353852, 536610815, 537132992] (.branch [77292577, 307648169, 417564466, 520093696, 537132992, 1073479680, 1073739836] (.branch [77292577, 307648169, 417564466, 459800575] (.block w6_41) (.block w6_42)) (.branch [77292577, 307648169, 417564466, 520353792, 1073479680] (.block w6_43) (.branch [77292577, 307648169, 417564466, 520353852, 530055168] (.block w6_44) (.block w6_45)))) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 553387968] (.branch [77292577, 307648169, 417564466, 520353852, 537131008, 1073479680, 1073632937] (.block w6_46) (.block w6_47)) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 656408575] (.block w6_48) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 843579336] (.block w6_49) (.block w6_50))))) (.branch [77292577, 307648169, 417564466, 520353852, 1073479680, 1073731456] (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 1073479680, 1073481664] (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 1058799616] (.block w6_51) (.block w6_52)) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 1073479680, 1073711091] (.block w6_53) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 1073677344] (.block w6_54) (.block w6_55)))) (.branch [77292577, 307648169, 418629427, 520353852, 537132992, 1073479680, 1073741760] (.branch [77292577, 307648169, 417564466, 553387968] (.block w6_56) (.block w6_57)) (.branch [77292577, 307648169, 520353852, 537132992, 954435378, 989321147] (.block w6_58) (.branch [77292577, 307746747] (.block w6_59) (.block w6_60)))))) (.branch [77326113, 307648169, 417564466, 520353852, 537132992, 954466290] (.branch [77292577, 417564466, 452450235, 520353852, 537132992, 1073479680, 1073631272] (.branch [77292577, 417564466, 441964217, 520353852, 537132992, 978845689] (.branch [77292577, 417333248, 452450235, 520353852, 537132992, 1057226748] (.block w6_61) (.block w6_62)) (.branch [77292577, 417564466, 452450226, 520353852, 1073479680] (.block w6_63) (.branch [77292577, 417564466, 452450235, 520353852, 537132992, 546570209] (.block w6_64) (.block w6_65)))) (.branch [77292577, 417564466, 520353852, 537132992, 844519081, 954435378] (.branch [77292577, 417564466, 520353852, 525751977, 537132992, 766093654] (.block w6_66) (.block w6_67)) (.branch [77292577, 452450235, 479978545] (.block w6_68) (.branch [77292577, 520353852, 536870912] (.block w6_69) (.block w6_70))))) (.branch [307648169, 417564466, 520353852, 535035710, 537132992, 614163489] (.branch [307648128, 417564466, 520353852, 537132992, 614203361, 1073479680, 1073741760] (.branch [77332479, 307648169, 417564466, 520353852, 535035710] (.block w6_71) (.block w6_72)) (.branch [307648169, 411273008, 520353852, 537132992, 614203361, 1073479680] (.block w6_73) (.branch [307648169, 417564466, 479978545, 520353852, 537132992, 1073479680] (.block w6_74) (.block w6_75)))) (.branch [307648169, 417564466, 520353852, 537132992, 614203361, 1073710880] (.branch [307648169, 417564466, 520353852, 537132992, 613941248, 1073479680, 1073710898] (.block w6_76) (.branch [307648169, 417564466, 520353852, 537132992, 614203361, 920649697] (.block w6_77) (.block w6_78))) (.branch [307648169, 417585074, 520353852, 537132992, 996449246] (.block w6_79) (.branch [417564466, 452450235, 520353852, 537132992, 614203361, 1073479680, 1073632937] (.block w6_80) (.block w6_81)))))))
  | 7 => .branch [77292577, 307648169, 307757055] (.branch [1197089, 77292577, 307648169, 417564466, 520353852, 536608831, 1073479680] (.branch [231168, 77292577, 307648169, 417564466] (.branch [153257, 262143, 77292577, 307648169, 417564466, 520353852, 537132992, 1073479680] (.block w7_0) (.block w7_1)) (.branch [260096, 77292577, 307648169, 417564466, 520353852, 536608831] (.block w7_2) (.branch [262143, 77292577, 307648169, 402882608, 417564466, 520353852, 537132992, 1073479680] (.block w7_3) (.block w7_4)))) (.branch [77070336, 77292577, 307648169, 417564466, 486270771] (.branch [8610848, 77292577, 307648169, 417564466, 520353852, 537132992, 1073479680] (.block w7_5) (.block w7_6)) (.branch [77292544, 307648169, 417564466, 520353852, 1073479680] (.block w7_7) (.branch [77292577, 302141480, 307648169, 417564466, 520353852, 537132992, 656177357] (.block w7_8) (.block w7_9))))) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 553387971, 996449246] (.branch [77292577, 307648169, 417564466, 453023772] (.branch [77292577, 307648169, 411272240, 520353852, 537132992] (.block w7_10) (.block w7_11)) (.branch [77292577, 307648169, 417564466, 520353852, 525598720] (.block w7_12) (.branch [77292577, 307648169, 417564466, 520353852, 536608831, 536839999, 1073479680] (.block w7_13) (.block w7_14)))) (.branch [77292577, 307648169, 417564466, 537132992, 553387971, 954466290] (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 844627945, 1073479680, 1073739836] (.block w7_15) (.branch [77292577, 307648169, 417564466, 520353852, 537132992, 1073479680, 1073701921, 1073710898] (.block w7_16) (.block w7_17))) (.branch [77292577, 417564466, 452450235, 520353852, 1073479680] (.block w7_18) (.branch [307648169, 417564466, 520353852, 537132992, 613941248] (.block w7_19) (.block w7_20)))))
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
private lemma c4_4 : w4_4.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma c4_5 : w4_5.all (blocked 4) = true := by decide +kernel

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
  · simp only [states, stateIndex, StateIndex.entries, List.all_nil]
  · simp only [states, stateIndex, StateIndex.entries, c3_0]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c4_0, c4_1, c4_2, c4_3, c4_4, c4_5]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11, c5_12, c5_13, c5_14, c5_15, c5_16, c5_17, c5_18, c5_19, c5_20, c5_21, c5_22, c5_23, c5_24, c5_25, c5_26, c5_27, c5_28, c5_29, c5_30, c5_31, c5_32, c5_33, c5_34, c5_35, c5_36, c5_37, c5_38, c5_39, c5_40, c5_41, c5_42, c5_43]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11, c6_12, c6_13, c6_14, c6_15, c6_16, c6_17, c6_18, c6_19, c6_20, c6_21, c6_22, c6_23, c6_24, c6_25, c6_26, c6_27, c6_28, c6_29, c6_30, c6_31, c6_32, c6_33, c6_34, c6_35, c6_36, c6_37, c6_38, c6_39, c6_40, c6_41, c6_42, c6_43, c6_44, c6_45, c6_46, c6_47, c6_48, c6_49, c6_50, c6_51, c6_52, c6_53, c6_54, c6_55, c6_56, c6_57, c6_58, c6_59, c6_60, c6_61, c6_62, c6_63, c6_64, c6_65, c6_66, c6_67, c6_68, c6_69, c6_70, c6_71, c6_72, c6_73, c6_74, c6_75, c6_76, c6_77, c6_78, c6_79, c6_80, c6_81]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, c7_8, c7_9, c7_10, c7_11, c7_12, c7_13, c7_14, c7_15, c7_16, c7_17, c7_18, c7_19, c7_20]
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

private def rowInput (r : Fin 30) : Fin 6 → Bool :=
  fun i => ([3, 4, 8, 9, 12, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 48][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 30,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 30, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 30,
    (18446740538850803712 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446740538850803712 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 30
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
      have h21 : truthMask < 2 ^ 30 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446740538850803712 : Nat).testBit (tableIndex x)) : False := by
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
  (340282366920920304802088460303430844416 : Nat).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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
  (18446740538850803712 : Nat).testBit (tableIndex x)

lemma dependsLast : ∃ x : Fin 7 → Bool,
    shifted (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ shifted x := by
  exact ⟨fun i => (36 : Nat).testBit i.val, by decide +kernel⟩

lemma restrictedNonconstant : ∃ y y' : Fin 6 → Bool,
    shifted (Fin.snoc y false) ≠ shifted (Fin.snoc y' false) := by
  exact ⟨fun i => (0 : Nat).testBit i.val,
    fun i => (25 : Nat).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma restrictEval : ∀ x : Fin 6 → Bool,
    shifted (Fin.snoc x false) = cofactor x := by decide +kernel

lemma lower (s : Nat) (h : HasCircuitSize 7 fullTarget s) : 11 ≤ s := by
  by_contra hlt
  obtain ⟨C, hfan, hsize, hrep⟩ := h
  have hbound : HasCircuitSize 7 fullTarget (9 + 1) :=
    ⟨C, hfan, Nat.le_trans hsize (by omega), hrep⟩
  have hshift : HasCircuitSize 7 shifted (9 + 1) := relabel_size sink fullTarget _ hbound
  obtain ⟨D, hD, hsizeD, hevalD⟩ :=
    gateFixGate_elim 6 shifted false 9 dependsLast restrictedNonconstant hshift
  exact rulesOut D hD hsizeD (fun y => (hevalD y).trans (restrictEval y))

end PEqualNP.Outside.V_meta_111856__k11_aux

theorem PEqualNP.Outside.V_meta_111856__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920304802088460303430844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920304802088460303430844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_111856__k11_aux.upper, PEqualNP.Outside.V_meta_111856__k11_aux.lower⟩
