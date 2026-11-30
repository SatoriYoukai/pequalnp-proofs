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

namespace PEqualNP.Outside.V_meta_112004__k11_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 46 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 46) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 46)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 46)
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

def roots : List Nat := [69124645106989, 46817715476918, 56181956484664, 66103874166720, 70231338770432, 70368710623232]
def target : Nat := 70368106518560
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (10, 20), (15, 37), (26, 32), (10, 11), (8, 11), (29, 30), (4, 31),
  (4, 18), (26, 28), (15, 22), (14, 18), (26, 38), (10, 35), (4, 5),
  (26, 30), (4, 11), (16, 18), (16, 17), (16, 20), (8, 22), (7, 27),
  (29, 27), (16, 37), (15, 17), (15, 39), (10, 17), (15, 28), (25, 32),
  (29, 37), (10, 5), (7, 20), (29, 32), (8, 12), (10, 32), (10, 12),
  (15, 20), (10, 30), (8, 5), (8, 33), (6, 32), (15, 18), (10, 23),
  (26, 33), (26, 37), (16, 40), (26, 27), (13, 17), (7, 11), (29, 40),
  (29, 31), (15, 5), (13, 21), (8, 34), (6, 20), (25, 27), (4, 27),
  (9, 11), (13, 37), (8, 20), (14, 27), (16, 23), (3, 5), (3, 17),
  (3, 30), (25, 20), (25, 37), (2, 27), (29, 11), (29, 18), (0, 5),
  (0, 17), (0, 21), (0, 28), (0, 30), (0, 33), (0, 38), (1, 5),
  (1, 11), (1, 28), (3, 12), (3, 19), (4, 19), (9, 12), (13, 20),
  (14, 20), (1, 27), (2, 5), (15, 38), (15, 19), (10, 33), (13, 38),
  (9, 20), (9, 32)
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
  if i < 1376 then
    if i < 688 then
      if i < 336 then
        if i < 160 then
          if i < 80 then
            if i < 32 then
              if i < 16 then
                ([70368710623232, 70231338770432, 46817715476918, 66103874166720, 56181956484664, 69124645106989, 68303971819496, 55079760172072, 69128941125613, 37454279874608, 46817711233072, 70368736779832, 69406168129528, 70319788259766, 70368744169472, 70319788253184] : List Nat).getD (i - 0) 0
              else
                ([14186787692999, 33554431, 46817693663232, 137405407231, 4264870010943, 23551028700745, 68855203372992, 70368728193072, 70368743137216, 70368743129088, 1244099070674, 65545387843128, 70364482764736, 68855204208630, 70368732436918, 55079760174632] : List Nat).getD (i - 16) 0
            else
              if i < 48 then
                ([55081907919928, 70364481724352, 70364482756608, 70319776520630, 69376103358008, 65970730172416, 70231305224192, 68855192672694, 70338168692280, 69126927089087, 69406160789048, 66103841652736, 70361597080877, 68807959566774, 70338176089656, 70368742782253] : List Nat).getD (i - 32) 0
              else
                if i < 64 then
                  ([69082836564406, 56075119165440, 68299675800872, 46729265987584, 68994386796544, 56181930328064, 69124612947968, 46815433494820, 65545392086974, 69126926808365, 44066385435008, 52879662521856, 69124638774312, 70361595688237, 66099578148096, 69124646155565] : List Nat).getD (i - 48) 0
                else
                  ([69128940074285, 70226841419581, 69124645385517, 69098539758632, 3025066958893, 69266547865071, 64443061540140, 69124645109549, 69124645109165, 64445343522238, 70335491732520, 70368736449576, 70365556506600, 56181947897904, 68856277770216, 64445335001526] : List Nat).getD (i - 64) 0
          else
            if i < 112 then
              if i < 96 then
                ([64445339014184, 70368743784448, 70335491727360, 64409910041014, 68305045692400, 70368736444416, 70368727928864, 56179272130088, 64443057312808, 70300058251296, 55079734345728, 55081907920440, 56145986132016, 68853996068840, 54975607209984, 68169754083328] : List Nat).getD (i - 80) 0
              else
                ([70319754706944, 15288984005591, 70302205737008, 70367031861184, 37452132126752, 26156600, 66103874158592, 69402410033088, 69406167146432, 70226835086904, 70368743792616, 68856278081534, 61005308575353, 68303971164096, 70368728186880, 68302897946592] : List Nat).getD (i - 96) 0
            else
              if i < 128 then
                ([68302898077632, 69131223105535, 70231338713088, 1102196312592, 13224211644864, 69406168129080, 70365892050925, 55080834047536, 2064772358167, 65970697666560, 66103874166272, 67343677218770, 68273905996840, 69128605540328, 69131222826989, 65527805320760] : List Nat).getD (i - 112) 0
              else
                if i < 144 then
                  ([69376096017976, 70368727406592, 70368743833581, 70368744120312, 37383412908032, 46817715427760, 46817715470336, 46817715476528, 52879662519296, 64995229376056, 65545253625400, 68299669509160, 68302898208704, 68807948032438, 69098533426216, 70200729738808] : List Nat).getD (i - 128) 0
                else
                  ([70367032893440, 70368744177208, 1239803052050, 44066364456960, 46729244180480, 55081907655720, 65509421734326, 68303972081640, 68807959697846, 68855170859008, 68994387845120, 69082837612982, 69376102309432, 70319788259376, 70355751214648, 70365556498432] : List Nat).getD (i - 144) 0
        else
          if i < 240 then
            if i < 192 then
              if i < 176 then
                ([46815433496996, 56179272127528, 66103866826240, 68303938650112, 68852654071744, 68855204207030, 68856266414518, 69401865821752, 70300058253312, 70317238116352, 70365891706861, 88449489334, 3302293962808, 35253108348928, 37454262304768, 51641067567607] : List Nat).getD (i - 160) 0
              else
                ([55079760434216, 64978053701176, 66103874165120, 68306119303144, 68719510077440, 68852653236160, 69126792854845, 69128941084648, 69269266038784, 70231331373056, 70302205730816, 70365556121576, 7397831, 106863468088, 2751330041910, 13224211647424] : List Nat).getD (i - 176) 0
            else
              if i < 208 then
                ([18727694179896, 43980486082560, 46817715196196, 56181956483120, 65970729123840, 68305044905920, 68994354642944, 70231337730048, 70335484007464, 70367032901622, 70368731594752, 70368741023678, 70368742080512, 3302319136312, 3405373185592, 9363435602310] : List Nat).getD (i - 192) 0
              else
                if i < 224 then
                  ([46265409214880, 46815411961856, 46817714641280, 46817715460404, 52776583299072, 52879637348352, 55079760174120, 56075093016576, 64409909909942, 64444261259702, 65509413149110, 66056629524864, 66073809395200, 66099546685440, 68807958518198, 68850897705398] : List Nat).getD (i - 208) 0
                else
                  ([69080554582308, 69082825939382, 69124645369133, 69127531143104, 69402409050048, 69956319256120, 70224157062445, 70317506551808, 70334417985536, 70338176032312, 70360187789312, 70368735789056, 70368736772096, 70368743112509, 32513984, 88471296438] : List Nat).getD (i - 224) 0
          else
            if i < 288 then
              if i < 256 then
                ([137438953471, 2751351019958, 2837229394358, 4260641103872, 4264902524927, 4398012956672, 4398014005247, 23502094589952, 23551050514431, 38004438390838, 38555402311736, 46267556960688, 46800132954160, 51228650035702, 57144532532799, 64995233570744] : List Nat).getD (i - 240) 0
              else
                if i < 272 then
                  ([65545383500214, 68852921671616, 69126916463030, 69128605581288, 69128907915264, 69128940429248, 70226841089325, 70319788054966, 70338176081920, 70361597075456, 70367021160886, 70368233463352, 70368718021063, 21813686, 32159021, 33546240] : List Nat).getD (i - 256) 0
                else
                  ([130258310445, 133176500160, 22037509709760, 55079760436776, 56181956154408, 56181956418616, 65527809564216, 68273907045416, 68303964476456, 68852922228708, 69124634480932, 69126792590637, 69127531839424, 69956326645758, 70317238122880, 70317506556196] : List Nat).getD (i - 272) 0
            else
              if i < 304 then
                ([70355758612414, 70364449210368, 70368240861176, 70368743062975, 70368744176054, 106837319224, 133143994304, 2200097652776, 4260608598016, 4264868970496, 14156219604992, 22037488731712, 46817718630903, 46817727217663, 48331255445951, 56178198388224] : List Nat).getD (i - 288) 0
              else
                if i < 320 then
                  ([56179271799848, 56181419613240, 56212524572671, 56323859242746, 64444269649846, 68306119565304, 68853996101612, 69124645109037, 69266547867631, 69401872113464, 69403483447272, 69956326596600, 70224156734765, 70231137435645, 70363877389613, 70363878784447] : List Nat).getD (i - 304) 0
                else
                  ([70368732430336, 70368742776832, 4296018624, 130290464045, 137405399040, 3025098421549, 3153915983149, 14186780295168, 18727676610056, 22309211612169, 22309233145133, 37471862397366, 46817581242676, 48477319993792, 51628082002358, 55079760502328] : List Nat).getD (i - 320) 0
      else
        if i < 512 then
          if i < 416 then
            if i < 368 then
              if i < 352 then
                ([60592891043448, 66103862630784, 67066450214855, 68850908192182, 68994387075072, 69124645066024, 70200736071224, 70231337377792, 70235600183359, 70319787145654, 70368711663679, 70368731601280, 70368732156196, 70368744174893, 2281982098, 962576048135] : List Nat).getD (i - 336) 0
              else
                ([1244097675264, 23502072782848, 32914464303055, 46729265709056, 46815433773348, 46817715427376, 56181956476928, 56181963882495, 64445343522750, 68848626210084, 69115988063532, 69124645101568, 69124645105956, 69124645106728, 69124646502399, 69128941404141] : List Nat).getD (i - 352) 0
            else
              if i < 384 then
                ([69406134632448, 70226975653823, 70231327031296, 70261906858439, 70366462195565, 70368727930912, 70368744119864, 1236951973888, 23551016960000, 44066385432832, 46815165340032, 46866671394815, 48059532565494, 55046474438704, 55079760436264, 56323858177592] : List Nat).getD (i - 368) 0
              else
                if i < 400 then
                  ([63893037258024, 63893037260200, 65545361686528, 66103875207167, 66108135579647, 67617414135753, 68849700082988, 69123235820800, 69124309562664, 69126894649344, 69128941122861, 69131221775661, 69131792203775, 70231338778623, 70238485867218, 70280294688329] : List Nat).getD (i - 384) 0
                else
                  ([70334417993216, 70338142535680, 70361596736813, 70364281438013, 70365890655533, 70368710631423, 70368712018642, 70368722363977, 70368735796736, 70368743972854, 70368744177600, 30568088007, 88449767862, 1241817088576, 1374357381119, 4823352090689] : List Nat).getD (i - 400) 0
          else
            if i < 464 then
              if i < 432 then
                ([14044884934917, 14186813849599, 14293625012223, 17489081655807, 23639478190079, 26302358742655, 37452132128800, 55079766504749, 56323725008504, 61692939607936, 64425613513768, 65545257852732, 66099578150272, 66099579196672, 66103873115392, 68855204159472] : List Nat).getD (i - 416) 0
              else
                if i < 448 then
                  ([69098540809768, 69124643001644, 69124644410624, 69124646434093, 69126927086893, 69128933744168, 70300058253344, 70361563529216, 70364448159039, 141902758082, 4269166029567, 13224236818368, 13327290867648, 23551032944591, 46729261744128, 46817710968864] : List Nat).getD (i - 432) 0
                else
                  ([47091452391725, 55105865520429, 55904729478189, 56181955501568, 64445313187840, 65420972244992, 66099578150656, 68303964479016, 69124645387693, 69124646172143, 69128940076845, 69128941123053, 69128941123437, 69262085125421, 70319788257312, 70335491735080] : List Nat).getD (i - 448) 0
            else
              if i < 480 then
                ([70355221733376, 70360187794688, 70361595966765, 70368742085888, 8191, 1040447, 1395410, 11740745, 4261412927, 7147096786, 48955917897, 1244131229695, 1513539969033, 23553310682843, 46800128710704, 46817715198372] : List Nat).getD (i - 464) 0
              else
                if i < 496 then
                  ([55046474307632, 55080825657392, 55081899399216, 56145977546800, 59761343738921, 64425613235240, 64443061542828, 64445339278392, 68849700050216, 68995796082733, 69124613644333, 69124646157741, 69124646158125, 69124646158317, 69124779341231, 69126926810541] : List Nat).getD (i - 480) 0
                else
                  ([69128940076461, 69128940077037, 69266546799917, 70093898752000, 70226808930304, 70231130054200, 70319772276784, 70368240803832, 70368736452136, 1102196310032, 9365583350166, 15288984003031, 16244982587693, 22395379397933, 25058259674157, 46250377091120] : List Nat).getD (i - 496) 0
        else
          if i < 592 then
            if i < 544 then
              if i < 528 then
                ([46267552766000, 46815429267488, 57144532530239, 64444269649334, 68851982065086, 68852654022592, 68856244600832, 69124645109677, 69129107846639, 69262251849007, 69266413630829, 69403483774952, 70231338426368, 70317506555936, 70355214013480, 70355221740990] : List Nat).getD (i - 512) 0
              else
                ([70368106258408, 70368106635264, 2069068376791, 44066381240320, 55081907658280, 56181956156968, 66103874164160, 67204996603848, 67340825092032, 68168646524887, 68303971819048, 68852922195936, 68855203897312, 68856277114816, 68856278032376, 68994388123648] : List Nat).getD (i - 528) 0
            else
              if i < 560 then
                ([69126927072573, 69131826814976, 69266514640896, 69406167801832, 70317238122496, 70368736713784, 70368744112128, 1048575, 7728087, 17569840, 25826344, 4261421055, 4262453311, 7148489426, 30575485383, 33252445143] : List Nat).getD (i - 544) 0
              else
                if i < 576 then
                  ([48955924479, 48967657033, 104152962088, 962583388615, 992640819655, 1102222138936, 1206349274680, 1239804103378, 1241817369298, 1244098005520, 1244098022098, 1244098792146, 1244099068114, 1244099068498, 1244105403351, 1270204419031] : List Nat).getD (i - 560) 0
                else
                  ([1285907613257, 1513540804671, 1513551504969, 1560784610889, 4823356334535, 5923400655425, 5925682637523, 9365600655798, 9434302831030, 15255731560448, 15255757381632, 15286836257735, 15288976277504, 15289009831935, 15393129234432, 15393136967679] : List Nat).getD (i - 576) 0
          else
            if i < 640 then
              if i < 608 then
                ([17489081658367, 17627628045320, 32847926124544, 32916595802112, 32916612050911, 35253108346880, 37383412645888, 37452114821120, 37454288461368, 37454682527798, 37471862396976, 37490250227256, 38004438341680, 38554328439344, 46265409212704, 46797985468448] : List Nat).getD (i - 592) 0
              else
                if i < 624 then
                  ([46817577015344, 46817715165600, 52741116132343, 52879663504952, 53981858831888, 54975581388800, 55044326690848, 55078686299168, 55078686430208, 55079751651360, 55079759516672, 55079760166912, 55079767900159, 55080834047024, 55113012617215, 56075119173176] : List Nat).getD (i - 608) 0
                else
                  ([56180345871920, 56181419547704, 56181419613752, 56181956288048, 56181956419128, 56181956484648, 56181959638649, 56182459801151, 56194942049913, 56212524572216, 56319563226682, 56594374016569, 57144532475448, 60863540051513, 60992323010104, 61003160827497] : List Nat).getD (i - 624) 0
            else
              if i < 656 then
                ([61005305421368, 61692939607424, 63893033063464, 64321460551680, 64409901521334, 64425609008168, 64443057315368, 64445339016744, 64445343210920, 64445343521206, 66073809392640, 66103866823680, 66103873118144, 66104948563944, 67206070476752, 68169753034752] : List Nat).getD (i - 640) 0
              else
                if i < 672 then
                  ([68240621180976, 68273907047976, 68299643682816, 68305029961776, 68807952177200, 68807958649270, 68807959517232, 68841110148396, 68849693758504, 68849697985836, 68851971447222, 68851981751592, 68853727633384, 68855188428848, 68855196818992, 68856270427176] : List Nat).getD (i - 656) 0
                else
                  ([69082830215216, 69115981730856, 69115985958188, 69115988063272, 69124309521704, 69124309562408, 69124645065768, 69126778001456, 69126920739896, 69126928137663, 69128873975784, 69128941125421, 69131222056383, 69406168129472, 69543774871546, 69943441743806] : List Nat).getD (i - 672) 0
    else
      if i < 1024 then
        if i < 848 then
          if i < 768 then
            if i < 720 then
              if i < 704 then
                ([69956323499966, 69956325613504, 70200737119800, 70226842468157, 70226969304632, 70226975637309, 70231136386877, 70231331045376, 70264591215575, 70300058247168, 70300058251264, 70302189754416, 70319780862000, 70319785040310, 70334417990656, 70335458181120] : List Nat).getD (i - 688) 0
              else
                ([70335491731488, 70355210000822, 70355755458494, 70355758612024, 70361261531136, 70361261536552, 70363877670335, 70363878782253, 70364274040376, 70364280373053, 70364482707392, 70364482763136, 70365892048173, 70366059820527, 70366999347200, 70367032696822] : List Nat).getD (i - 704) 0
            else
              if i < 736 then
                ([70367032900022, 70367032901568, 70368173408237, 70368239820736, 70368240860728, 70368718351319, 70368727404544, 70368727924736, 70368735794176, 70368736448544, 70368736583216, 70368736778288, 70368739933817, 70368740957630, 70368742735872, 70368742741288] : List Nat).getD (i - 720) 0
              else
                if i < 752 then
                  ([70368743830829, 70368743847407, 70368743971254, 70368744174632, 330256, 344082, 33210349, 1409982509, 2147747856, 2281979922, 2852126738, 104178783272, 134553280493, 137606742018, 276019453997, 552306262038] : List Nat).getD (i - 736) 0
                else
                  ([824969306117, 962577031231, 966334144575, 1102330546834, 1106492328656, 1236950925312, 1237521072128, 1239636331024, 1239802707968, 1239836262399, 1374356332543, 2200122823720, 2303176873000, 2749048061988, 3023657672704, 3025066262528] : List Nat).getD (i - 752) 0
          else
            if i < 800 then
              if i < 784 then
                ([3302293965368, 14045019169159, 14049180950981, 17627645350952, 18729824357912, 22313507628617, 23551025546760, 23553310680667, 30850765817792, 30850765819840, 37452132390912, 37453205999656, 37455353747512, 45310484503506, 46265405020192, 46797985189920] : List Nat).getD (i - 768) 0
              else
                ([46815164504448, 46815165333504, 46815433496868, 46815433775524, 46815567729062, 46817581242804, 46817714634752, 46817715460532, 46817715476900, 46866649587711, 47092593523126, 47093734373823, 47973364779730, 48055236549046, 48059511032530, 48331234467903] : List Nat).getD (i - 784) 0
            else
              if i < 816 then
                ([48477319994304, 51539632513024, 51641049997767, 52879662521344, 54123761589970, 54975607472128, 55078686563840, 55079760171040, 55079767569903, 55080833261056, 55081881829376, 56077803522576, 56143838648320, 56145986125824, 56178197405184, 56178198380544] : List Nat).getD (i - 800) 0
              else
                if i < 832 then
                  ([56179271802408, 56179272129576, 56181930658320, 56181955493888, 56181956417584, 56181956484608, 56182124256826, 56319428992568, 56319563210296, 57006925790781, 57041453310015, 57144507359295, 59486398714920, 59765639757417, 61692935413248, 61692939605248] : List Nat).getD (i - 816) 0
                else
                  ([63875857388584, 63893037260712, 64321460273152, 64409905797168, 64425609270312, 64443031486464, 64445330757680, 65420968001536, 65545257852860, 65545392037432, 65970731220991, 66000794943936, 66000794946496, 66017974814272, 66056617990528, 66056628476288] : List Nat).getD (i - 832) 0
        else
          if i < 928 then
            if i < 880 then
              if i < 864 then
                ([66056629518336, 66073802055168, 66073808344064, 66099571856384, 66103848993216, 66103848995776, 66103873117568, 66103873117952, 66103874163968, 66103874164544, 66103874166208, 66103874166783, 66103874510802, 66103874822120, 66103875149816, 66104947908584] : List Nat).getD (i - 848) 0
              else
                ([66104948039624, 66106156146642, 66106424303606, 66106726293458, 66107632263160, 66108103073791, 66241480908738, 66963370992071, 67066425041351, 67214828194514, 67341395238848, 67343645756114, 67343676874688, 67531514783305, 67617393157705, 68169754214400] : List Nat).getD (i - 864) 0
            else
              if i < 896 then
                ([68240621312048, 68255653435808, 68273899705384, 68299675800616, 68299675803048, 68299675803432, 68299676849448, 68302897422272, 68302897946560, 68302898077664, 68302898339776, 68303970768168, 68303971688416, 68303971811328, 68303971819456, 68303971819488] : List Nat).getD (i - 880) 0
              else
                if i < 912 then
                  ([68306118647744, 68719498543104, 68719509241856, 68719510208512, 68805676536100, 68807926218752, 68807959648304, 68823663170600, 68848615723300, 68848625652992, 68853727895528, 68853727944680, 68853995413440, 68855204200448, 68856262170672, 68994380464128] : List Nat).getD (i - 896) 0
                else
                  ([69080543957284, 69080554577920, 69080555633060, 69082804125696, 69082834459062, 69098507599872, 69098533428776, 69098539717672, 69118259419574, 69118270045630, 69123235124480, 69123235815424, 69124303229992, 69124644405248, 69125786237366, 69126792593197] : List Nat).getD (i - 912) 0
          else
            if i < 976 then
              if i < 944 then
                ([69126924983742, 69126927089599, 69127531798464, 69128604884928, 69128929450404, 69128941117440, 69128941125037, 69128941125101, 69128941125160, 69128941387757, 69128941469695, 69129108911599, 69130081279936, 69130082254838, 69131088609261, 69131088871421] : List Nat).getD (i - 928) 0
              else
                if i < 960 then
                  ([69131189616640, 69131211430326, 69131793252351, 69220276566454, 69262252897775, 69266413647343, 69266546816495, 69268695612927, 69269258698752, 69376069861376, 69388988259960, 69393283227192, 69404557516784, 69406167932912, 69406168121344, 69925859171896] : List Nat).getD (i - 944) 0
                else
                  ([69943434354232, 70093899800576, 70218312261176, 70218318610366, 70224156737325, 70226841419709, 70226841435965, 70228452753389, 70228453081069, 70231103897600, 70231137107949, 70231271669759, 70231338385408, 70231338565632, 70231338704896, 70231338754048] : List Nat).getD (i - 960) 0
            else
              if i < 992 then
                ([70231607205924, 70232748056621, 70234190897170, 70235567677503, 70238453713618, 70261880709575, 70280272881225, 70280294409801, 70317238122528, 70317506558372, 70319787219328, 70319788194230, 70337639211008, 70337639218232, 70352940032000, 70352940037420] : List Nat).getD (i - 976) 0
              else
                if i < 1008 then
                  ([70361597080616, 70361597083053, 70361597083437, 70364475366912, 70364482379712, 70365549108776, 70365555466176, 70365858496512, 70365892042752, 70366462197741, 70366596429807, 70368073089024, 70368106643454, 70368140197888, 70368173752319, 70368576405501] : List Nat).getD (i - 992) 0
                else
                  ([70368710953488, 70368710967314, 70368711319597, 70368728193024, 70368732125600, 70368732158372, 70368736706560, 70368736779776, 70368740676908, 70368742781992, 70368742784429, 70368742784813, 70368743060781, 70368743061942, 70368743825408, 70368743915520] : List Nat).getD (i - 1008) 0
      else
        if i < 1200 then
          if i < 1104 then
            if i < 1056 then
              if i < 1040 then
                ([70368743964672, 70368744112127, 70368744161277, 70368744177645, 63, 455, 1609, 2176, 2560, 2770, 5421, 6582, 7736, 8128, 57351, 204809] : List Nat).getD (i - 1024) 0
              else
                ([278528, 280722, 385047, 696365, 835638, 983096, 1040384, 1048576, 1051328, 1065154, 1114688, 1392640, 1400831, 2091775, 3153985, 4243846] : List Nat).getD (i - 1040) 0
            else
              if i < 1072 then
                ([6332677, 7340480, 7397376, 7405567, 8380927, 8586760, 10626057, 11535936, 11739136, 11747327, 12021467, 12576383, 15984591, 20978048, 21532964, 21807104] : List Nat).getD (i - 1056) 0
              else
                if i < 1088 then
                  ([25173504, 26148864, 30400446, 31462656, 32153600, 32439743, 32489277, 32505856, 33169384, 33349622, 33497080, 33551661, 33552822, 33553976, 33554368, 134234242] : List Nat).getD (i - 1072) 0
                else
                  ([503316487, 1409286189, 1441445165, 1711276041, 2281701376, 2281703570, 2303515062, 2550136886, 2571950518, 2684357136, 3187671063, 3758096440, 3784252984, 4261412864, 4294967295, 4294967296] : List Nat).getD (i - 1088) 0
          else
            if i < 1152 then
              if i < 1120 then
                ([4294970048, 4296016064, 4296016448, 4327481280, 4462739650, 4865393216, 6577998546, 7147094016, 7147102207, 7180648447, 8556382975, 12985565249, 17582522758, 26105348357, 30064771520, 30097285056] : List Nat).getD (i - 1104) 0
              else
                if i < 1136 then
                  ([30568087552, 30568095743, 30601641983, 34326184447, 35970352648, 35996507704, 44090524681, 44122682669, 47244641856, 47277154240, 48955916288, 48989470719, 51237621467, 51506054783, 66538440655, 70866966576] : List Nat).getD (i - 1120) 0
                else
                  ([85899352448, 86167785764, 88449482752, 88450324918, 103079222784, 106837311488, 106838302264, 124419841982, 128849024256, 130258305024, 130259006765, 130268935469, 132540014015, 132942667581, 133143986176, 133145042880] : List Nat).getD (i - 1136) 0
            else
              if i < 1168 then
                ([133151334336, 134217736168, 134250897384, 134586482669, 135694131190, 136902090744, 137405404461, 137405405622, 137405406776, 137405407168, 137406447615, 137406799871, 137412804607, 137417146367, 137440018432, 141768523840] : List Nat).getD (i - 1152) 0
              else
                if i < 1184 then
                  ([141901692928, 141903088338, 141909090759, 141935247359, 144587115218, 168008106439, 274845425663, 276018896905, 276050916653, 276287332397, 405136356653, 412417531905, 550158516230, 552327764406, 638205614518, 962072731648] : List Nat).getD (i - 1168) 0
                else
                  ([962575990784, 962609545215, 966872064199, 1099478138879, 1099511955456, 1100048564736, 1101122437128, 1101148397112, 1102195982336, 1206375095864, 1236950581248, 1236951695360, 1236984127488, 1239233677458, 1239803748415, 1241212338239] : List Nat).getD (i - 1184) 0
        else
          if i < 1280 then
            if i < 1232 then
              if i < 1216 then
                ([1241246943936, 1241815973888, 1241827714633, 1241849528319, 1241951322818, 1244097955986, 1244098726592, 1244099067904, 1244099076095, 1244099767039, 1244109696731, 1245508356863, 1288189595355, 1374355980288, 1374357102591, 1374389534719] : List Nat).getD (i - 1200) 0
              else
                ([1511828692992, 1511862034432, 1512466096129, 1513539764224, 1513573318655, 1515821948955, 1516090105919, 1517835985481, 1520117967579, 1649234100223, 2061584687104, 2061617848320, 2063698485263, 2064771973120, 2064805527551, 2198989701120] : List Nat).getD (i - 1216) 0
            else
              if i < 1248 then
                ([2198990094335, 2201171525680, 2748779905024, 2750121934892, 2751329206272, 2751330044086, 2751330048438, 2837250365878, 3024731414568, 3025066917928, 3025066964269, 3025067237421, 3025073250605, 3025077445677, 3025099472877, 3027348660269] : List Nat).getD (i - 1232) 0
              else
                if i < 1264 then
                  ([3027348938815, 3029362977517, 3050836762925, 3068016632877, 3153947440429, 3158210953197, 3162673700911, 3298535866368, 3302292979712, 3302293970488, 3405398351416, 3852452479038, 4127263268925, 4260607557632, 4260609646592, 4262017540141] : List Nat).getD (i - 1248) 0
                else
                  ([4262017884205, 4263158734902, 4264366694456, 4264869666861, 4264869806134, 4264869953592, 4264870010880, 4264870019071, 4264871062271, 4264877351423, 4264881546879, 4269163937792, 4269164980991, 4269166027007, 4269166027391, 4269197492223] : List Nat).getD (i - 1264) 0
          else
            if i < 1328 then
              if i < 1296 then
                ([4294934782463, 4312114652799, 4398015053823, 4398046511103, 4410934558784, 4410963926976, 4681583566849, 4810366525440, 4823348936704, 4823360677449, 4823382491135, 4823486324931, 4840934613447, 4859322443337, 4947771932671, 5373510606919] : List Nat).getD (i - 1280) 0
              else
                if i < 1312 then
                  ([5924474527817, 7431705501741, 8675804569727, 8813277086080, 9345853079552, 9363301368068, 9363431358464, 9363453172150, 9434302568886, 9434320132534, 11564607127990, 11564623911350, 11633326610870, 13194146873344, 13219915628800, 13224204304384] : List Nat).getD (i - 1296) 0
                else
                  ([13224211652544, 13327316033472, 13774370161094, 14018779586560, 14044878602240, 14044910761261, 14149037897005, 14149063718189, 14156212207616, 14156245753856, 14173802127750, 14182324953349, 14186284376512, 14186784539014, 14186786627845, 14186787635648] : List Nat).getD (i - 1312) 0
            else
              if i < 1344 then
                ([14186787692544, 14186787700735, 14186788023255, 14186788676095, 14186796279759, 14189472050135, 14190545789439, 14222758045647, 14293617606656, 14293651161087, 15287910130127, 15288976607760, 16245007758637, 16249278603757, 16348061807917, 16386885345775] : List Nat).getD (i - 1328) 0
              else
                if i < 1360 then
                  ([17454755471360, 17454780637184, 17489073274880, 17489106829311, 17592152489984, 17592160878591, 17626554172928, 17696347526184, 18691706257408, 18727668023296, 18729841663544, 18798543576632, 18798561140280, 19826651825192, 20928848135736, 20928864919096] : List Nat).getD (i - 1344) 0
                else
                  ([20997567618616, 21990244089856, 22033192715264, 22037477195776, 22037488733888, 22038562604616, 22038584106984, 22123388084160, 22123409055680, 22265121087488, 22309200986112, 22309211616557, 22309212169261, 22309480047661, 22313529163757, 22395400926509] : List Nat).getD (i - 1360) 0
  else
    if i < 2064 then
      if i < 1712 then
        if i < 1536 then
          if i < 1456 then
            if i < 1408 then
              if i < 1392 then
                ([22399675416557, 23138611168840, 23409260176905, 23502061043712, 23502073061376, 23538043135496, 23546163307529, 23549317424704, 23551027586057, 23551028495936, 23551028699136, 23551028707327, 23551028981467, 23551029536383, 23551162934987, 23553298661376] : List Nat).getD (i - 1376) 0
              else
                ([23553310404315, 23553332215807, 23553578837631, 23568611223503, 23639466442752, 23639478468607, 23639499997183, 24101187216975, 24103334962783, 25058280650029, 25062555690605, 25144159024429, 26250852687872, 26250873659392, 26302346166272, 26302358744831] : List Nat).getD (i - 1392) 0
            else
              if i < 1424 then
                ([26302379720703, 26388245512192, 26388258095103, 30850782601152, 30919485300672, 31672512980237, 31672530285869, 31741232461101, 32847925862400, 32847943426048, 32914448318464, 32914481872895, 32985315278848, 32985331269631, 33871536760109, 35046949904384] : List Nat).getD (i - 1408) 0
              else
                if i < 1440 then
                  ([35115619057664, 35115635828735, 35184388866048, 35253091565568, 37383395344384, 37452132388896, 37452132390944, 37454279088128, 37454279610400, 37454279868416, 37454284118454, 37454295859199, 37454414108850, 37471862413750, 37471866640822, 37490258812472] : List Nat).getD (i - 1424) 0
                else
                  ([37520818315263, 38004438390966, 38004442585526, 38021618260406, 38278175305773, 38554328438832, 38555402312248, 38555410701880, 38589762051640, 38696231197426, 39517978359871, 43980465111040, 44049205565440, 44066385428480, 44066385434880, 44066386270646] : List Nat).getD (i - 1440) 0
          else
            if i < 1488 then
              if i < 1472 then
                ([44066396970944, 44066398011391, 44068667414930, 44068935571894, 44068935850422, 44068936407478, 44070681451456, 44113630076864, 44113641611200, 44117891489791, 44616543951238, 46179509862400, 46179510124544, 46265387712512, 46265409476992, 46267535196160] : List Nat).getD (i - 1456) 0
              else
                ([46267556174208, 46267556960560, 46267959613878, 46729265152000, 46729265971200, 46729265994166, 46729277726720, 46729277734911, 46731547691154, 46731816124470, 46731816130998, 46746848510342, 46797985470464, 46800111140864, 46800132937776, 46800132947968] : List Nat).getD (i - 1472) 0
            else
              if i < 1504 then
                ([46800535607350, 46815143526400, 46815165059328, 46815165061504, 46815165337856, 46815165340064, 46815432937728, 46815432939904, 46815433490432, 46815433756964, 46815433768960, 46815433775542, 46815444120877, 46815445516287, 46816507367724, 46817312823728] : List Nat).getD (i - 1488) 0
              else
                if i < 1520 then
                  ([46817559445504, 46817580978468, 46817581259060, 46817693669814, 46817693943954, 46817693948342, 46817694498870, 46817694505398, 46817697907078, 46817710446592, 46817711226880, 46817711233056, 46817711233462, 46817711249586, 46817711282230, 46817714639104] : List Nat).getD (i - 1504) 0
                else
                  ([46817715191808, 46817715198390, 46817715427632, 46817715460144, 46817715460534, 46817715474724, 46817715474742, 46817715476788, 46817715476790, 46817715476864, 46817715476896, 46817715476912, 46817715476983, 46817715478527, 46817715485111, 46817715681727] : List Nat).getD (i - 1520) 0
        else
          if i < 1616 then
            if i < 1568 then
              if i < 1552 then
                ([46817716525494, 46817716525558, 46817716591606, 46817717582263, 46817718622710, 46817718630838, 46817724063678, 46817726101942, 46817726102975, 46817727011254, 46817727012854, 46817727216054, 46819426752959, 46822010444214, 46822011492854, 46822011493366] : List Nat).getD (i - 1536) 0
              else
                ([46822580870134, 46830600378870, 46830701042167, 46853685829566, 46859524019501, 46859534644525, 46861806001599, 46864960117174, 46864960118774, 46866649579520, 46866671116287, 46866671393206, 46866683133951, 46955155478966, 46959484000758, 47005553041453] : List Nat).getD (i - 1552) 0
            else
              if i < 1584 then
                ([47005553319981, 47091431415853, 47091452393901, 47091462878509, 47093713117229, 47134402065709, 47230032345526, 47230133008823, 47917764041654, 47918837914046, 47966217682944, 48054666058166, 48054667172278, 48059509637120, 48059531450806, 48059543191551] : List Nat).getD (i - 1568) 0
              else
                if i < 1600 then
                  ([48103623090175, 48241094680576, 48241106214912, 48245356093503, 48329543965110, 48329544169910, 48330181573047, 48331233427456, 48331255241142, 48331255443775, 48331266981887, 48335551462399, 48378478067712, 48378500087807, 48477328383936, 48511679733696] : List Nat).getD (i - 1584) 0
                else
                  ([49439896041927, 51215765133750, 51224354019766, 51228646889910, 51490642000310, 51497017061669, 51498090934573, 51499299043767, 51570200601031, 51628078848438, 51638919819751, 51640966904310, 51641042599936, 51641064413622, 51641076154367, 51677037920255] : List Nat).getD (i - 1600) 0
          else
            if i < 1664 then
              if i < 1632 then
                ([52742190004735, 52776558133248, 52845302781952, 52879654131712, 52879662514176, 52879669862336, 52879670902783, 52883420618296, 52883421601336, 52883958537920, 52909727293376, 52909734633408, 52913988706303, 53980784958984, 53980785745464, 54975607341056] : List Nat).getD (i - 1616) 0
              else
                if i < 1648 then
                  ([54976680951848, 55078686301728, 55078686432768, 55079735001128, 55079759519232, 55079760172333, 55079760172584, 55079760213037, 55079760436280, 55079762277417, 55079764399404, 55079766463784, 55079766504488, 55079767515112, 55079767556077, 55080095716397] : List Nat).getD (i - 1632) 0
                else
                  ([55080808087552, 55081907657768, 55081907917864, 55081907918896, 55081907919912, 55081907920424, 55081907985976, 55082444529208, 55082444791352, 55082444856888, 55084056190696, 55088417215529, 55097208476972, 55105529976104, 55105865520168, 55105871852845] : List Nat).getD (i - 1648) 0
            else
              if i < 1680 then
                ([55109824946152, 55109832286184, 55110160490477, 55110328260079, 55221662930154, 55354705196073, 55629784454188, 55801650257965, 55904393933864, 55904704307245, 55904729437224, 55904729480749, 55904735769901, 55930499282221, 56042336220207, 56075110580224] : List Nat).getD (i - 1664) 0
              else
                if i < 1696 then
                  ([56075118182400, 56075118837760, 56075126562816, 56075126571007, 56078877261880, 56078877269560, 56111089518088, 56111089524280, 56143838646304, 56143838648352, 56145959976960, 56147596744760, 56178172231680, 56178198385664, 56179245973504, 56179272061992] : List Nat).getD (i - 1680) 0
                else
                  ([56179272064040, 56179272064552, 56179272122368, 56179272130104, 56179808736808, 56179809001016, 56181419283496, 56181419612208, 56181930335800, 56181931311160, 56181931318840, 56181938914824, 56181947111424, 56181947633696, 56181947891712, 56181948094520] : List Nat).getD (i - 1696) 0
      else
        if i < 1888 then
          if i < 1792 then
            if i < 1744 then
              if i < 1728 then
                ([56181955499008, 56181956149248, 56181956482088, 56181956482104, 56181956484152, 56181956484656, 56181956484729, 56181956485119, 56181956542015, 56181957533240, 56181957533304, 56181957549818, 56181959630456, 56181960728510, 56181962817341, 56181963824696] : List Nat).getD (i - 1712) 0
              else
                ([56181963825144, 56181963882040, 56182090702392, 56182090718906, 56186251451960, 56186252500600, 56186252500728, 56186285006456, 56186419224120, 56186419224314, 56194841386616, 56199539007032, 56199539007422, 56208061833021, 56212021255736, 56212021256184] : List Nat).getD (i - 1728) 0
            else
              if i < 1760 then
                ([56212498415616, 56212498423807, 56212531970047, 56212559183872, 56219706280658, 56319395438136, 56319396486712, 56319396503096, 56323723959864, 56323832020992, 56323833416402, 56323865575423, 56349964591103, 56732114951736, 56732115000894, 57037191897088] : List Nat).getD (i - 1744) 0
              else
                if i < 1776 then
                  ([57037199237120, 57144029158968, 57144029216312, 57144506318848, 57144539873279, 57148828548863, 57174571089920, 57174597304319, 57290597080640, 57290601275328, 58804137049673, 59490694731368, 59490698928104, 59752686695464, 59761341633576, 59761347966253] : List Nat).getD (i - 1760) 0
                else
                  ([59778792043821, 59903112262761, 60311368021037, 60580006141496, 60588595027512, 60592887897656, 60885485690880, 60885489934336, 60934441608777, 60992319856184, 61005279264768, 61005291005513, 61005312819199, 61005442809595, 61022891098111, 61555467091583] : List Nat).getD (i - 1776) 0
          else
            if i < 1840 then
              if i < 1808 then
                ([61572680515584, 61658579868032, 61675759738368, 61692910239744, 61692931217792, 61692939607808, 63893033065512, 64321460420608, 64407628058916, 64424539643392, 64425613237800, 64425613516328, 64441987667236, 64441987669796, 64442793104680, 64442793385384] : List Nat).getD (i - 1792) 0
              else
                if i < 1824 then
                  ([64443053019428, 64443061507368, 64443061539108, 64443061539880, 64443061542316, 64443061542700, 64443061818668, 64443063645485, 64443195774382, 64444239446016, 64444264619520, 64444269648310, 64445343241516, 64445343519784, 64451718583597, 64718006564141] : List Nat).getD (i - 1808) 0
                else
                  ([64871216381952, 64957115734400, 64978049506872, 64995203219456, 64995224197504, 64995233570360, 64995233570616, 65420941852672, 65420963659776, 65420972228608, 65507140014372, 65509391335424, 65509417484288, 65509421537718, 65509421668790, 65527779164160] : List Nat).getD (i - 1824) 0
            else
              if i < 1856 then
                ([65527800971264, 65527809515064, 65527809547832, 65541231337344, 65542573167916, 65542573511980, 65543772887478, 65543781474230, 65544846629302, 65544855215550, 65544985189944, 65544989433784, 65545227468800, 65545249001764, 65545257869116, 65545391054720] : List Nat).getD (i - 1840) 0
              else
                if i < 1872 then
                  ([65545391740204, 65545391890358, 65545392020926, 65545392037816, 65545392070460, 65545392078848, 65545392085430, 65545392086584, 65545395240959, 65558377652223, 65687155318328, 65687160610814, 65957809618879, 65970718638080, 65970722832384, 65970730180544] : List Nat).getD (i - 1856) 0
                else
                  ([65970731212800, 65975025142464, 66000794951616, 66017974816448, 66017974820800, 66039449655296, 66056597012480, 66056628474112, 66056629522688, 66069514426816, 66073776881664, 66073808346624, 66073809387520, 66086694297152, 66090989264768, 66099567661312] : List Nat).getD (i - 1872) 0
        else
          if i < 1968 then
            if i < 1920 then
              if i < 1904 then
                ([66099567663488, 66099571858944, 66099578142720, 66099578150144, 66099578150784, 66099578844461, 66099579191296, 66099579198848, 66099579199232, 66099579199424, 66099580239871, 66100987434285, 66100988130605, 66103841660864, 66103842704064, 66103849000896] : List Nat).getD (i - 1888) 0
              else
                ([66103853188672, 66103858436096, 66103862624256, 66103862628608, 66103865776576, 66103866818560, 66103871020928, 66103873110016, 66103874161344, 66103874164736, 66103874166144, 66103874166528, 66103874166592, 66103874166656, 66103874166727, 66103874166729] : List Nat).getD (i - 1904) 0
            else
              if i < 1936 then
                ([66103874166765, 66103874224071, 66103874371529, 66103874863085, 66103875002358, 66103875207104, 66104142602212, 66104276819910, 66104377483207, 66104948039656, 66105283452909, 66105284149229, 66105585442761, 66106155868096, 66106424303552, 66108103065600] : List Nat).getD (i - 1920) 0
              else
                if i < 1952 then
                  ([66108134531071, 66108135579584, 66108136620031, 66375597045001, 66375597602093, 66375865480493, 66379893063625, 66379893620717, 66380161499117, 66516291698625, 66654032633792, 66654032682950, 66924547454213, 66928843472837, 66932802904064, 67065946841024] : List Nat).getD (i - 1936) 0
                else
                  ([67065946898368, 67066417643520, 67066450157504, 67066450212295, 67066451197951, 67070208311295, 67207681097728, 67340824747968, 67343644360704, 67343677915135, 67345086504959, 67482558865408, 67482559143936, 67482559700992, 67615702654912, 67615702859712] : List Nat).getD (i - 1952) 0
          else
            if i < 2016 then
              if i < 1984 then
                ([67617381416960, 67617413930944, 67617414133577, 67617414971391, 67619696115675, 67619964272639, 68167572651983, 68169720922112, 68276053744696, 68276054793272, 68291085866280, 68291086917032, 68298601927968, 68298602059008, 68299673703720, 68299675145472] : List Nat).getD (i - 1968) 0
              else
                if i < 2000 then
                  ([68299675841837, 68299676063016, 68300011345197, 68300749675824, 68301817257016, 68301823284520, 68301823548856, 68302898208736, 68303960152480, 68303968673192, 68303971816488, 68303971816936, 68303971817888, 68303971818920, 68303971818984, 68303971819501] : List Nat).getD (i - 1984) 0
                else
                  ([68303971860461, 68303972204543, 68304240254956, 68304307363821, 68305012391936, 68305045430240, 68305045692352, 68306103703600, 68306112224312, 68306119565288, 68307159490559, 68574620824873, 68578916843497, 68719476736000, 68719508750336, 68719509028864] : List Nat).getD (i - 2000) 0
            else
              if i < 2032 then
                ([68719509798912, 68805677584676, 68807952308272, 68807956421046, 68807958724608, 68820844468726, 68823661843496, 68824736783920, 68841111196972, 68842307770806, 68842319305142, 68842319306678, 68848357774592, 68848358053120, 68848594190336, 68848627537188] : List Nat).getD (i - 2016) 0
              else
                if i < 2048 then
                  ([68849431647528, 68849431926056, 68850773958452, 68850875891712, 68850907354368, 68850908191158, 68850908192694, 68850909239734, 68850909240758, 68852620722176, 68852642529280, 68852653793216, 68852889157632, 68852910690596, 68852922507236, 68853727666152] : List Nat).getD (i - 2032) 0
                else
                  ([68853992953132, 68854800719808, 68854801555440, 68855069155264, 68855069974516, 68855195818486, 68855201061302, 68855201062838, 68855202878756, 68855203158454, 68855203159478, 68855203930084, 68855204159424, 68855204208576, 68855204413439, 68856270691896] : List Nat).getD (i - 2048) 0
    else
      if i < 2400 then
        if i < 2224 then
          if i < 2144 then
            if i < 2096 then
              if i < 2080 then
                ([68856278079926, 68856915484671, 68994376171520, 68994376450048, 68994386100224, 68994386801965, 68994387058688, 68994387148800, 68994388189184, 68994388197375, 68995460538408, 68995764625453, 68995796088109, 68995797131309, 69020492144901, 69021565886765] : List Nat).getD (i - 2064) 0
              else
                ([69038477321225, 69038477325613, 69038745756717, 69063106277408, 69065254025264, 69080286146816, 69080286148992, 69080522424320, 69081695433005, 69082836279296, 69082836425142, 69082836547632, 69082837473718, 69097466016768, 69097466019328, 69098537653288] : List Nat).getD (i - 2080) 0
            else
              if i < 2112 then
                ([69098539753472, 69098539757600, 69098539758893, 69098539760680, 69098539761192, 69098540037160, 69098540807208, 69098875302957, 69100681174072, 69100687242280, 69100687522872, 69107196802089, 69115719628072, 69115719630248, 69115988062500, 69115989114796] : List Nat).getD (i - 2096) 0
              else
                if i < 2128 then
                  ([69118269764648, 69118270044598, 69123203661824, 69123236101504, 69123504256292, 69124577998124, 69124612953389, 69124613603368, 69124613649709, 69124619280645, 69124619936045, 69124623574025, 69124623578413, 69124624131117, 69124630253600, 69124633923840] : List Nat).getD (i - 2112) 0
                else
                  ([69124633926016, 69124634476544, 69124634620205, 69124634755072, 69124638118912, 69124638121472, 69124638769152, 69124638773280, 69124638774573, 69124638776360, 69124638776872, 69124638815277, 69124639036456, 69124640879657, 69124642968872, 69124642971048] : List Nat).getD (i - 2128) 0
          else
            if i < 2176 then
              if i < 2160 then
                ([69124643000612, 69124643001384, 69124643279912, 69124644967716, 69124645098796, 69124645101613, 69124645105696, 69124645106944, 69124645106980, 69124645106984, 69124645106988, 69124645107117, 69124645107183, 69124645107501, 69124645107565, 69124645109741] : List Nat).getD (i - 2144) 0
              else
                ([69124645109759, 69124645123373, 69124645123375, 69124645123503, 69124645371181, 69124645371309, 69124645371693, 69124645387565, 69124645387711, 69124645388077, 69124645437245, 69124645451071, 69124645453824, 69124646114344, 69124646155629, 69124646155757] : List Nat).getD (i - 2160) 0
            else
              if i < 2192 then
                ([69124646156141, 69124646157613, 69124646158253, 69124646171949, 69124646221677, 69124646417709, 69124646499629, 69124779324717, 69124779324847, 69124779341103, 69124779343279, 69124779603375, 69124812879151, 69125775612342, 69125786238390, 69126760431616] : List Nat).getD (i - 2176) 0
              else
                if i < 2208 then
                  ([69126792592685, 69126792592813, 69126792852781, 69126792854973, 69126792855357, 69126792869165, 69126792871229, 69126920475688, 69126926114176, 69126926810413, 69126926810559, 69126926810925, 69126926824879, 69126926949814, 69126927070509, 69126927081472] : List Nat).getD (i - 2192) 0
                else
                  ([69126927086911, 69126927088054, 69126927089069, 69126927856941, 69126928203775, 69127329464125, 69127497233727, 69127498629120, 69127530782720, 69127532117952, 69127799578560, 69127800274916, 69128604529704, 69128874016748, 69128908611629, 69128933741608] : List Nat).getD (i - 2208) 0
        else
          if i < 2304 then
            if i < 2256 then
              if i < 2240 then
                ([69128937971628, 69128940074477, 69128940074861, 69128940076333, 69128940076973, 69128940352813, 69128940986340, 69128941117420, 69128941122925, 69128941123565, 69128941124004, 69128941125485, 69128941125568, 69128941125604, 69128941125608, 69128941141999] : List Nat).getD (i - 2224) 0
              else
                ([69128973628781, 69129075357167, 69129075359727, 69129107846445, 69129108897775, 69129510500205, 69130070579638, 69130081204662, 69131087557933, 69131222130624, 69131222966262, 69131223102765, 69131223105517, 69131760041984, 69131760050175, 69131792201005] : List Nat).getD (i - 2240) 0
            else
              if i < 2272 then
                ([69131792482303, 69131793596415, 69162394902983, 69220276435382, 69235979777064, 69262084060461, 69262084076845, 69262085109037, 69262085387565, 69262117614893, 69262219343279, 69262251832621, 69266380092909, 69266380095469, 69266412582189, 69266413633517] : List Nat).getD (i - 2256) 0
              else
                if i < 2288 then
                  ([69266522038727, 69266540467240, 69266546816431, 69266547848685, 69266547848687, 69266547851245, 69266547864877, 69266547864943, 69266547867119, 69266548127215, 69266548195327, 69267621740535, 69268694283565, 69268695348719, 69269232222207, 69269232549888] : List Nat).getD (i - 2272) 0
                else
                  ([69269264990208, 69269265055744, 69357312874928, 69376100212280, 69376102367232, 69393275887160, 69393283227576, 69398114014464, 69399187428648, 69399188804904, 69401839665152, 69401871127808, 69401872113208, 69401872113592, 69401873161784, 69401873162040] : List Nat).getD (i - 2288) 0
          else
            if i < 2352 then
              if i < 2320 then
                ([69402376536064, 69402402684928, 69402409705408, 69402409836480, 69403482791872, 69403483709416, 69404556533696, 69405630930920, 69406156396976, 69406163934840, 69406164983352, 69406164983736, 69406166750504, 69406167080504, 69406167080760, 69406168186879] : List Nat).getD (i - 2304) 0
              else
                if i < 2336 then
                  ([69406671446015, 69543767514680, 69681582907392, 69816437915625, 69818585661433, 69819021901824, 69907459660214, 69907471194550, 69907471391158, 69925851831864, 69925859221048, 69943441694264, 69951890071096, 69951896395580, 69952024288824, 69952030629822] : List Nat).getD (i - 2320) 0
                else
                  ([69952164863936, 69952165896128, 69954704300470, 69954715000768, 69954716033014, 69955916602936, 69955923992568, 69956185038392, 69956192411644, 69956293099520, 69956314913206, 69956326449142, 70092725280758, 70093866270720, 70093892419584, 70093898424320] : List Nat).getD (i - 2336) 0
            else
              if i < 2368 then
                ([70093898768384, 70182214023476, 70182337567158, 70182348192182, 70182348257718, 70200703582208, 70200735735808, 70200736030264, 70200736087608, 70200737078840, 70218178043448, 70218184376124, 70222747778816, 70224124575744, 70224150724608, 70224156996909] : List Nat).getD (i - 2352) 0
              else
                if i < 2384 then
                  ([70224157013293, 70224157065005, 70224157078829, 70224157783341, 70224158111021, 70224693671725, 70226304218413, 70226304548157, 70226438436141, 70226438782399, 70226499542584, 70226505875256, 70226830727476, 70226839314236, 70226840395520, 70226841091885] : List Nat).getD (i - 2368) 0
                else
                  ([70226841353533, 70226841378616, 70226841411584, 70226841417005, 70226841417021, 70226841419320, 70226842484735, 70226943148032, 70226964961718, 70226973548478, 70226975307053, 70226975587775, 70227042770880, 70227043794880, 70228451702061, 70230794509880] : List Nat).getD (i - 2384) 0
      else
        if i < 2576 then
          if i < 2480 then
            if i < 2432 then
              if i < 2416 then
                ([70230801891320, 70231136056621, 70231136411584, 70231137394680, 70231304159231, 70231306264576, 70231306616832, 70231312621568, 70231316963328, 70231322787840, 70231326195712, 70231326752768, 70231330390016, 70231335616512, 70231336681472, 70231337656320] : List Nat).getD (i - 2400) 0
              else
                ([70231337705472, 70231337721856, 70231338491904, 70231338696704, 70231338762240, 70231338770439, 70231338770495, 70231338770887, 70231338772041, 70231338773202, 70231338775853, 70231338777014, 70231338778168, 70231338778560, 70231741423622, 70231842086919] : List Nat).getD (i - 2416) 0
            else
              if i < 2448 then
                ([70232715206701, 70233050046473, 70233620471808, 70233620474002, 70233888907264, 70233888907318, 70234023127568, 70234526441495, 70235096866872, 70235566637056, 70235599134783, 70235600183296, 70235600191487, 70235633737728, 70235633740480, 70235801510082] : List Nat).getD (i - 2432) 0
              else
                if i < 2464 then
                  ([70236204163648, 70238452318208, 70238485864448, 70238485872639, 70239895153407, 70244324335681, 70248921292800, 70248921293190, 70257444118789, 70261403541504, 70261403541952, 70261873311744, 70261906857984, 70261906866175, 70265664954879, 70267309123080] : List Nat).getD (i - 2448) 0
                else
                  ([70275429295113, 70278583410688, 70278583412288, 70280261140480, 70280294686720, 70280294694911, 70282576391899, 70282844825215, 70297877211087, 70302172184576, 70302205734944, 70302205736960, 70317204570112, 70317225548160, 70317238120704, 70317238122912] : List Nat).getD (i - 2464) 0
          else
            if i < 2528 then
              if i < 2496 then
                ([70317473005568, 70317494538532, 70319385600000, 70319385606576, 70319654035456, 70319654041908, 70319779674550, 70319784909238, 70319785105846, 70319786864932, 70319787006390, 70319788186038, 70319788257572, 70319788259328, 70319788259712, 70319788261375] : List Nat).getD (i - 2480) 0
              else
                if i < 2512 then
                  ([70321499535807, 70324653652982, 70332773825015, 70334384439296, 70334409612800, 70334417991680, 70335484010024, 70335488513064, 70335490339880, 70335491347496, 70336565469184, 70336565476912, 70337631755320, 70338164348976, 70338172886584, 70338172935736] : List Nat).getD (i - 2496) 0
                else
                  ([70338174694440, 70338174983736, 70338175024696, 70338175049216, 70338176087080, 70338176088112, 70338176089600, 70338176090111, 70338679406143, 70342631431736, 70342638829306, 70351161654905, 70351597854720, 70351597862784, 70352936539436, 70354136258998] : List Nat).getD (i - 2512) 0
            else
              if i < 2544 then
                ([70354147991552, 70354147999670, 70355348561464, 70355355959224, 70355616996920, 70355624394556, 70355725058048, 70355746871734, 70355758604288, 70355758610870, 70360154243072, 70360185705728, 70360187796864, 70360187797248, 70360456224768, 70360456230180] : List Nat).getD (i - 2528) 0
              else
                if i < 2560 then
                  ([70361260102952, 70361585340708, 70361589355560, 70361589683240, 70361595690413, 70361595690797, 70361595950381, 70361596015917, 70361596032301, 70361596040448, 70361596753197, 70361596802349, 70361597015341, 70361597079844, 70361597080832, 70361597083647] : List Nat).getD (i - 2544) 0
                else
                  ([70362166179117, 70362726193590, 70362737926144, 70362737933750, 70363743171885, 70363744566589, 70363845230592, 70363867044278, 70363878440365, 70363878776832, 70363878783414, 70363938496056, 70363945893688, 70364247883776, 70364280042797, 70364281430016] : List Nat).getD (i - 2560) 0
        else
          if i < 2656 then
            if i < 2608 then
              if i < 2592 then
                ([70364281435437, 70364281437752, 70364415655871, 70364415655936, 70364416696383, 70364447814957, 70364448161215, 70364448161599, 70364449207615, 70364449210367, 70364471024000, 70364481369344, 70364482420672, 70364482510784, 70364482559936, 70364482761984] : List Nat).getD (i - 2576) 0
              else
                ([70364482762752, 70364482764288, 70364482764799, 70364750159808, 70364751192064, 70364751200228, 70364986081223, 70365522952192, 70365548778536, 70365556448808, 70365890936237, 70365891010496, 70365891985389, 70365892050880, 70366058427693, 70366059492847] : List Nat).getD (i - 2592) 0
            else
              if i < 2624 then
                ([70366194040777, 70366428921856, 70366440662601, 70366461080877, 70366462474093, 70366462476287, 70366629208000, 70366630240256, 70366630248432, 70367334891474, 70368094902710, 70368172356909, 70368207306752, 70368240852992, 70368240861120, 70368609943421] : List Nat).getD (i - 2608) 0
              else
                if i < 2640 then
                  ([70368609959936, 70368636116536, 70368643514366, 70368710623295, 70368710623687, 70368710624841, 70368710626002, 70368710628653, 70368710629814, 70368710630968, 70368710631360, 70368710680583, 70368710828041, 70368710903954, 70368711008279, 70368711458870] : List Nat).getD (i - 2624) 0
                else
                  ([70368711606328, 70368711663616, 70368711671807, 70368711671808, 70368711674560, 70368711688386, 70368711737920, 70368712015872, 70368712024063, 70368712715007, 70368713777217, 70368714867078, 70368716955909, 70368717963264, 70368717963712, 70368718020608] : List Nat).getD (i - 2640) 0
          else
            if i < 2704 then
              if i < 2672 then
                ([70368718028799, 70368719004159, 70368719209992, 70368721249289, 70368722157568, 70368722159168, 70368722362368, 70368722370559, 70368722644699, 70368723199615, 70368726607823, 70368727400448, 70368728191008, 70368728193056, 70368731599104, 70368731600896] : List Nat).getD (i - 2656) 0
              else
                if i < 2688 then
                  ([70368732119040, 70368732151808, 70368732381184, 70368732387760, 70368732420404, 70368732434724, 70368732436528, 70368732436864, 70368732438527, 70368732641727, 70368733551606, 70368735590903, 70368735795200, 70368736575488, 70368736714296, 70368736777256] : List Nat).getD (i - 2672) 0
                else
                  ([70368736779816, 70368736780287, 70368736837183, 70368737844986, 70368739983360, 70368739991424, 70368740827062, 70368740974520, 70368741007164, 70368741015552, 70368741022134, 70368741023288, 70368742088064, 70368742088448, 70368742642980, 70368742781220] : List Nat).getD (i - 2688) 0
            else
              if i < 2720 then
                ([70368742782208, 70368742785023, 70368742923702, 70368743046461, 70368743055360, 70368743071544, 70368743104512, 70368743109933, 70368743112248, 70368743126335, 70368743129023, 70368743129087, 70368743134464, 70368743135232, 70368743135616, 70368743136768] : List Nat).getD (i - 2704) 0
              else
                if i < 2736 then
                  ([70368743137279, 70368743194567, 70368743342025, 70368743481298, 70368743694308, 70368743833536, 70368743896941, 70368743899135, 70368743923696, 70368743972800, 70368744103934, 70368744120256, 70368744169470, 70368744169535, 70368744169927, 70368744171081] : List Nat).getD (i - 2720) 0
                else
                  ([70368744172242, 70368744173860, 70368744174848, 70368744175103, 70368744175487, 70368744175664, 70368744176000, 70368744177087, 70368744177152, 70368744177469, 70368744177598, 70368744177640, 70368744177654, 70368744177656] : List Nat).getD (i - 2736) 0

def w2_0 := unpackStates codebook 25 [329064099190147331,11462239402207085418,208576605446105601,238994971343147340,1303527187366016518,1328000714245866446,1303512335437464528,116250913485030545,9656587379232932608,116257454718733319,544376002535293696,1085955754520963585,1297869027357360919,1658608896798885848]

def w3_0 := unpackStates codebook 96 [7135693374480320772,437709001510294286,1090449865827674881,2449962381159641344,2449959915846894544,4223993280201873,73330910108278035,2456485997845549930,288235392691535887,349596319138317529,73751786904617222,286551738024960,288232150074113540,1375584850274223634,1657708474420756915,433400013444435475,288123234031361,14412384183920298500,11750736180752354817,286534773899521,2450083687881377299,3555082838387785729,1815325795597484789,334429657223024945,327955731394863616,2450048503272907264,10886044731249393698,283343606251777,543267595789638675,1090434065633574913,107262856869581568,13408060520002097920,487088264839426,16214109851603816964,432840362025879044,288084478662401,432774392304441649,1391977696413882113,2453903864061053956,2222521347343505,73767335894642707,1661584645011150061,195083051225683731,1369098367510181121,1391977477657002318,793089913582715323,17749005337921065834,2453903202111128578,11322637718273529615,10385888995814043137,25353293862657]

def w3_1 := unpackStates codebook 70 [1369096060617950980,11246358048238141718,1657611210525704452,1685191867068665363,78271033282600708,454111215485975,1590640446634300676,1657630346768029441,94033533194358020,10958127671615423488,294705735459228673,487519057726539459,1081805109702270211,271346374398055191,73753891440099590,1090459352895063040,78271033047913239,398291588898231063,72908100710367491,437718942816076823,1375569334773159695,1657691981746341279,1599345314577121555,287608290940673,402530107434983955,1369095418546421761,73637674237362585,325969012554339072,1369095418680645377,287660049891662,1684347442139432211,1375584849888540194,2384374592460163875,1015294616437400087,10953880391458592516,1586366597647049729,294705735504500481,382247871870730662,1666638625889261313,7644580451625672226,13510240429241272324,1507586]

def w4_0 := unpackStates codebook 96 [360289095638957061,7279224377110037673,435179022872282626,434880673052901633,73750857447178241,288089258788096,287578158906629,146791420852766243,73757520702734596,434885363157184768,73750883233759233,288089387697408,360289095504934149,1874904824265442486,146871685201593866,73757954494432772,146876083248112128,218990448247637508,73756346985807873,288089258919168,360289095538307589,129765569665958468,144623183922791938,288795469377700102,288115332022278,360576059449668869,18015805888761758159,344249394092443907,289576199859013124,507219827966869766,288115264913409,360294584473143813,346219718929418849,144607790777107458,288222370399629,360289086915401221,1514616875517084151,721628194481964554,360289095789838598,15205559742723392722,109217792917766660,435270286638712322,195064373553987585,73748692682997761,4683744738049328384,72536031920861719,94051125151212288,1441153006102844416,432858022545524234,288093002530817,9661347105012302356,5503119554592704001,108439334306587392,4714777340863927873,25106597493162325,1044750794860594,3602896409319291442,116867091490013266,12908160961295622912,2522017290858266881,2522017428297220430,124694664518369978,1441153006084887552,4683760320129270535,63844887]

def w4_1 := unpackStates codebook 96 [3602883893835270405,2522032310358901136,4277200106815766,332460430419336227,81909223828684801,2522032297408200803,1081710075296350486,329910662955672320,4228739235840278,1036677987107425827,240964570314068756,9445174323169132559,433106512173401604,288088221024257,238712770500382484,2522032499140395009,2522016985915588870,72908096682328398,1441152993247892480,433163686778046025,288078859337729,1082591243591090964,11467009080604435200,2522017226433757445,78305105006595585,10962605923000259584,284580825268481,115161748398703651,1595118697970860033,9665569230051016705,283288040112388,399273044823587,4227772532731939,3602918399558025507,328536273624104975,570886228380561920,20843592252596736,78254338829320242,5626121840097629184,7715792066457895173,4235353492422657,15565847691416796692,349315943673233924,505768773182096135,224901577377317123,360289095539490817,15854078067623462107,142150360813995780,75444175750891012,288080831776000,360289095504944389,10593873702854722042,736906986603809284,432912908016419078,73757467166965761,288115026560256,360289095504920581,510032662195995582,435216410562632963,73748659531218945,0]

def w4_2 := unpackStates codebook 96 [360289606605987333,3964575051365876865,145487400062223882,73757516407767302,432930504436425472,3609354738876028673,1595143986184656655,1447626918140843777,454041226468065685,1447626930572754945,72990066183570264,442222482313909271,2528490836880267009,801132858907754497,269940099025471508,432919531158045447,9805462294549954561,73811400983643649,6490812967349523456,415645795614982,3603005261207700259,4708021935181725697,25106356978925934,1281145795028018,2464032299151265586,103621274360554240,73784926829093632,11178778704434504448,2522016985915588868,72904037938241793,442197192759776256,1441152996093394945,114019355817345456,288282835419395,3824681987889868820,288089561891078,1018100638644526371,9661347104962216468,217158030431683342,284788562067457,14128917935313749268,72998861890716422,383879882945024,217727577454876195,1441152994498576385,452915227777172455,2522016917063204865,288312900190557,449819003033363732,1441153006762721281,8936008075882922402,2522016901964693505,336600882020747,272224785403123747,10962605922347843585,285770531209477]

def w4_3 := unpackStates codebook 96 [10242029983426087429,287664611787009,459107677277520163,1441153006880161793,272208292728930723,73094459608269062,332741905397654272,3756846520249548801,4333307271663779841,11539066674634489857,2522017067519967492,2522016942965915912,2522017054635065665,116250415217050041,3602961280506081792,7936275670761518,4690289006007569458,129268530906087710,4690570488437616449,10466662681346785642,81627747631043585,75437179585380608,13484621713774220288,218145108489404674,72909723099535105,284911015494935,208578455317732116,221830048611631879,224900177217978748,1441153006108409857,288743869741269254,792634660034183430,366763007168054789,437975068157673863,294703812247553,360289095538964997,16146530568426021634,433186776522229251,3625709978634158081,72940563668816204,1661602237198239731,95739976632863779,1595118700136104321,15425970064614168321,72819705919919105,86131832552100864,6062689527691748206,2522016902468009985,216647857036395439,284786364252258,185513999901759267,283176370962691,72505245594355235,1125328557056]

def w4_4 := unpackStates codebook 96 [1441153006105068037,465863076705862893,288088724340737,2311472513094054932,8008244945491460355,10890548328309915649,283343874687233,6562870561331803412,73198341982257414,17227394895609664512,436173050103268868,288088741117953,981806709016517652,72917004444500227,2522020790725448704,1441153006627212383,193958249203369200,73751881662333190,17515624855151383552,433072427312940548,288093321297921,2522016920887214868,73751894547235078,2522016950633370624,3606825360346401283,9881831395084140959,287578712441103,18240512255400369955,298844411677702,1138886238696099107,2522016910604959745,1365441859417081599,570551092059976192,108439359358828609,213148396083861313,1508777351113174593,421439874554522433,1819742176565906497,13416786264472047937,3627158019645767685,3602883782954189224,3602881528096358842,1094953465722962407,137414764280033792,1618695869837824,3602883894628665906,3602886042106986986,116867439281700898,10390456678000312576,14925773609651798017,283223615602959]

def w4_5 := unpackStates codebook 96 [2522016958787092997,2522032498750325171,73636643059339225,4277100254929664,325986613329049123,1094937665010362881,14641770450099970816,5858112539248957701,2522017428298162994,73652036641555075,586312522545963776,196508078444779810,2522016970382180353,5478571922415489671,5490450903150437120,197633916634411601,2525956448436031075,5836748832058114463,15159999315477418289,288093354855941,17875912825336297236,433745328429139460,288087751262209,18092085607449952020,433748626964022788,294698058252289,18236200795525795860,433750825987278340,288095670108161,238712770500389908,288088808232705,9877519887126081812,73886167774332417,10814268609612489472,110923131073435394,1441153380289347846,2522032498750326299,383879882015155,2522017226433761074,793134924940845317,1445095545526690574,792717247629763679,17299452073032912916,72518375309379078,410137602058763,401671474919768355,2522016958873010177,76718574151992734,12115527426946573056,283124831355141,82229176123366435,119102747040104704,2464031951126986753,105028649247257088,10314087575935329024,2522017342397874433,73171549640787380,0]

def w4_6 := unpackStates codebook 96 [8224432785554014725,3602886002632493824,16803493332310295996,14425592563370164225,10030079354017546245,421721082155892738,15798932050037482817,15870978935991845125,793350630796574981,3405085356264740402,15794702517260064833,15866756565969275650,6138981348501752578,4690851966967558667,17749022594744005201,4260654808113922,9608679365157643,10886338293916443403,1444248320253755649,16527388244996850099,1444248110384546049,94034632473051830,1036674117427006208,81909222543949076,10030079328314851368,181010447505424386,11385387561007448356,327661831585793,12327478084516685844,2460100178443597061,3036270578202452736,1819735730694592769,213077709008413234,72825139053704754,2882607273974300712,792635437674922427,1441153006107274245,288790049229635846,433474548004815110,84730581703000065,288428578899200,3468616142327121428,4225754015793153,1081712819444979235,487255273721176855,72906159652077827,1441152993268732951,401949651562988368,2522016914832818177,73637742956839321,405362548172792576,81934571500929025,17015379808]

def w4_7 := unpackStates codebook 96 [2531892768721274629,1671142225752559115,1445117875622452786,1657325913093768470,80242406346331953,3660635506546711,360338603609534469,10593873754310509310,279510149649990402,73877307256809222,73833321993666573,360289076781650944,73768435373114144,3660301505724429,360326457492497157,2091381067209918812,6270418062275706881,72509643640877059,1441152994502313216,80227051331716681,937068680400544512,288095736169728,5986409809077983252,133160020379435270,288411684438278,1657609780316885554,16722991320729487636,267456216156930818,1441153006071059456,542440764270024707,2543127521174683661,1072238590296475,11971467270258296099,7926789657609581060,1657764682405973298,4765652837617230371,4117162028810895773,6851126286465832719,7712116480125174168,3661047404953601,111784048879698723,2522016898860908545,331103323882901,4683744718824347969,72584410436350545,2820097796053017344,118539448675860481,4683744719059222529,1193492384187363915,2522016898911240193,283240795472176,1615397331861795,711598771722546,1619795377371954,5834223445510706,2161744464371000099,55851456276]

def w4_8 := unpackStates codebook 52 [454119852934149,2815903210722665492,1801730272341852599,1661601861905749524,1657615084651886883,576923732984036899,7638106074613291265,373820888153411092,2528598571823143196,9853260903899939,77687243912952340,73837724838247203,792634661024369408,81934511369310213,363417395419748096,73768756639236937,1661552298419361536,73489244462594339,2528506260089931031,946954475556412963,2522017046213297408,82192445882433537,3037418511161959168,2095311821281099777,83881355873026049,102197454023238400,1444248110603966208,2525112230822290177,2595482564220616717,321092409688077,13484647002541463045,8432992110517879042,11297488367845377]

def w5_0 := unpackStates codebook 96 [288089260151814,284803610305542,288089260462598,288089260152070,288089260152326,284803744250886,442197192808333845,145425831895826433,145196033775830532,145426931217663492,144833194938663687,361136883360663044,432346685585489935,360289095538312362,1513298539634102629,73802519008184066,12043751307842888704,73750996563591939,226305885625263104,3674938422071394610,286998908633411,294704079962418,72905107083267590,298363479660700672,288795447919640838,1513246880522305798,628258745105065732,184372706832417794,2379364053245363202,360326474622047488,177914201350738705,1441439961664717060,432918495702156309,72909758834692353,5836953206333374545,810941502548485120,284790725404422,146580318917296435,145777675426923268,144922255380513543,290702104060823044,146589115008222467,146591314031478276,145197133287458051,144891469054936580,288291089887748,288089260153094,286989748854534,288089260137222,288089260207878,286985453888774,284790725601030,286989748857094,288089260153350,284803727469318,2311753988120510997,4756650119674266883,217306394104561665,286985488236545,290749383060817971,13619429557193999619,199025898295722753,288952845485540100,72906447431663877,3674938416971388160,2594140460725305608,73468357652840709,433473683324272680,144604496168091649,72906425956827395,73750850579006976,17727856987687363584,13620574127407694344,1513210587226751745,4378985105]

def w5_1 := unpackStates codebook 96 [284803610033414,74365468961735460,73504552363569920,9852745223045153,284910984269830,217321771781981220,288803196040642864,288803200335610115,184932096341442819,217300971238261762,226306023029407745,2522300582371272705,73750850579072512,684553847821382400,184935656785773570,361453452532123394,86412822282698753,1513253459642810429,684835215994062084,685398165377385474,199290880597885954,73521044031669250,1441156289409516833,433494639778333200,4683744737780897024,4683744724979946752,4683744737813992704,73786087000322816,139618232766171904,268252249892193282,427285611733713922,78306118635553794,72906425765463552,72906425765529088,72906425765594624,73750850634188288,73750850634253824,73750850582808064,73468276208240128,72936112485107200,8288312168617878528,150026166999318975,288291089875719,433511046569991972,218145326190952449,218145326207729665,361134635633475585,433473675891965953,433473669902499841,433473678676983809,433473675506089985,218145326258061313,73748682012753921,1513210587311117568,73786026333963266,433473679717174016,433473678693761025,217300922936983553,433473705067544581,433473679733948417,433473705201762305,433473705252093953,283744733036545,146671552627479828,150026167720608006,2594074699625465348,792634784437240070,288089260543494,288089260200454,288089260544006,284782252697350,446700792385372693,435441793319043073,284782131742203,18160202551763665429,1112430202373]

def w5_2 := unpackStates codebook 96 [284790725409798,284790725661446,284803727474182,1513210595833412117,708760588444369922,139899660512068356,14777717756631712453,140479103139906305,217306468796662532,286985488236545,3674938671179506242,83885053855138056,217301731480045056,73468275208814593,73468284669072640,294141355008198421,4554011483884815619,222083761057234945,291000071711958021,146885983147721987,146887082659349252,471826853527618308,288785719718118146,216737905672978691,284790860611585,298363479660691989,5836666230324337701,4294692549181977,3674938422071403074,2594109674399727894,82194146353283867,2882641311606387456,284790802224384,2824601396341572629,86412822953787393,217300923356413987,217300923373191169,217300923389968385,217300923406745601,144622074831699969,288795469646135555,284790726393859,327667953967682,15998474731229742101,16070532324663755273,16214647512739611145,16286705106777539081,16358762700815467017,14269092473715556873,1513210587226689026,150027275050549749,226333716958479108,84727284056981796,72906425770444288,72906425770509824,72906425770575360,361134564106307072,286985588899841,298363479660626453,504973255145160966,216746628499898627,140457993459204357,218145396168655618,4755802327542398977,590815981487718434,287140090281985,361134602548530694,2594074497879512321,4554011483884815619,222083761057234945,146905774357021997,144862881752614147,419758852]

def w5_3 := unpackStates codebook 96 [288089260075014,848853075096326,18086966360998948,11827460068870210,17223453847054386197,12179422246615646729,446738192960586242,73748681912090625,3602880814411027712,288089261277185,2601141329981474099,144664969844097286,145164147938625028,144666069171242500,361136947802080263,2594363939923902977,3243440644896851203,433473671580221701,361416114301173761,433473678710538241,433473683643039745,217300926426644481,218153010323652609,288089261277185,649637674948298275,433473753352045319,217306399120949249,286985488236545,284790809217030,11026500742042289173,11170615930118145034,11242673524156072970,8360369762638955530,433511046570057474,5130444406011396097,13272952531223511041,577588838700941570,504976011323375617,285903122923521,73750996748075315,74365468961747712,73469375736186368,73191199178688000,590815980494791680,290202916051353601,3674938416990257153,288805012811809032,288797311935447301,288805038581612806,288796255373492483,288796379927544070,73769602445738246,1513210600112067840,2234371454890346250,288089830326540,11602973932486985251,11675019088400482819,14485265255879672323,14557322849917600260,298363488265765380,288798600425637123,504977906594742534,288797702777471235,432918826498130182,284803745513473,433473753352045347,435441793369374721,432346689576240333,2594358176174441678,145468712676557572,145236715706058244,147136671798854404,147137771310482180,147138870822109956,147139970333737732,66308]

def w5_4 := unpackStates codebook 96 [1410690632564998,288089260139270,288089260216326,73468284670493702,288089260216582,72904225507934982,432346676691342592,432346676691339975,1513210595833938632,126107386653312002,14561544974551351954,141605003046617602,218145396168655618,4755802327542398977,590815981370277903,432346685585489921,432346676741670532,432346685264497354,432346685264497356,432346676691339981,432346685264497359,432346685264497360,432346689576239787,285881659949714,1513214989568177941,361453452532123394,88157743059435521,367927376996741888,433473709681278977,361416115693682689,433473675120214017,217300927668158465,217300927684935681,144668254403952641,72906425956827908,305883276853760,782788507319081764,783069982295786498,287392548308321282,783351457272497154,783632932249207810,207453654922494978,141588510372398082,217338264489821954,2324368541745157,361162236552877619,73750850584446464,288080788784640,218154192261416483,288089261277185,73786026333989924,1441153006108412672,288157945890412,72909758561846795,17871972175612154880,15926417136638231041,11819134276476338691,17871972175662285315,18304317739889852938,17944029769649881603,18016087363687809546,18088144957725737482,18232260145801593354,11891191887643804170,9297118485148860931,9801522760055521803,9873579237485838854,298363479675830790,288805983474417925,288805987769385221,288805996359319813,288806000654287107,504971408309223683,1410691202286340,1410690632616198,288080787595782,442197192808333845,290202920732196865,432632549716787459,432346689576240340,286985486994316]

def w5_5 := unpackStates codebook 96 [284790725774854,1410690632617734,73468284670545926,288089260217606,288080787516678,298363481018008085,288798643375309062,146650129414226182,7062496346170720518,298363479660635136,288798647670276358,432918839383032070,284803745513473,298363479660691989,25124211420823814,262904272562226724,288816415866487305,294704079962374,432346676672857109,432346676741670538,284782134691467,12539710216805286421,150026166982543617,160450658099594756,432910507398136070,288081493426177,1302947671589402389,72909870168344066,446700853573144832,2243918519004758017,72903759033794819,6351201378895143936,285117712957699,73802519011263268,86131347252716544,13768911440251986944,507240997793761027,218145108757840131,72909723100577793,284803601929472,2594074510672527893,73849952610092603,514536261828617216,6219754215296729347,6431731054952934993,124484507501347328,4755891649925562880,8084805762220752930,3674938402093072385,3674938422071394669,305883275919813,216689707199824179,3674938408853307393,2594074846509924614,114036948003389872,288210089410819,193694366412714276,288300283724035,252241161568519204,72905872157704451,5774740626546893824,288386183069955,442799720801646628,1]

def w5_6 := unpackStates codebook 96 [2594074511687158022,106963944303822379,10030360799422657280,3674938611049955585,288291089875608,14411856357672193587,2594074512243032065,432806414218495538,3674938756326227969,313579857314485,338868624780083,287191578261043,83654143192970803,75491368868786944,82809718266999552,3731744108917504,3189111684807543362,4683827458818720256,5857864930976813312,5866590629486612747,12471874747569284110,290223790749845250,2594074580221955843,217442872662754131,284785123786753,5702683032503436324,285117712957699,73802519008200996,2594074497788552192,72852759988219139,2824601395613217536,2104025455579561985,3473119743726256129,86412882361909249,4294693009621088,4755806219837377858,951104011568677321,2091398719512641610,86412823943643137,3602880823254319117,1519964879021408257,226305885620856863,1513223773598253341,452932819963039748,4759847430820986881,440088510136335,4231139788011827,102231491657664036,366520002314056448,16776533442561]

def w5_7 := unpackStates codebook 96 [3674938640628451590,2594075026898551048,361220446250795269,236743545177899009,2615184013769310470,1513210789056546054,88157743055438619,222083761005011968,80276443472626738,2091398659596956416,86412823943643137,1513226019096756237,336450575211782,336450575231780,937068680594916644,3674938447070893312,866974904300405435,3660325884067841,284803610236934,286985487177990,286985453734918,286985487178246,284790809086726,1513210587260371221,74365468961735428,73468284831073792,73468284831139328,72909724220851712,73468276241270272,73468284717762048,72906447112439296,284790754514176,590815980494717973,294690642788353,286985487622406,286985487622662,286985487622918,284790725780486,284803610238214,72906142170348038,226305885621134336,1513210609523491077,839364977638055171,839646452614759170,839927927591469826,126388861629956866,113441012701332482,329613794815116290,214209054363551498,736908086115435522,433473753352045319,435441793369374721,432346685264628660,432346685264628661,432346685281274808,432346689576242107,2594074497879507967,147419246287223811,145485205333935620,144625387241014788,288226665367044,3674938409555858699,399136209764614,102231491657664036,72909724214887936,432346670366401536,2594074498282160635,361136883360663044,432346685585489935,432346685264628674,432346689576239508,1513210587311113150,16358762703399224068,3676626150190481922,10593052363289986826,66306]

def w5_8 := unpackStates codebook 96 [3674938421283009286,288226665365911,454119827707147,3660300584291650,14557322901960590101,16070532324697244683,15998474730676158980,226305885621125635,144673765752635790,75444244470367748,2594089899565257984,291555325083976982,144953041706091779,433511046569984766,433473713976246273,433473670959464449,218154121411559425,72909759422267393,2594074498298942720,73750996563592027,2311766078369702912,144572610683666691,73002229145076512,294141355058537472,216990973383738185,225182192807313409,432346689578467329,432346676691340254,432346676741670112,1513210600145158860,366520002347860740,72909758801510401,150026166937854976,73750996949467911,72536100640342528,94068717337260800,439985031700886272,442478669247741953,72986711781212161,226331174388376576,4690217542081773829,361136883547128343,88157841843689217,73786125118354199,1519684520618761728,361155583665308443,217311760298213644,217311768886640901,288797445079433477,218145349024350470,2243918518736322561,288089830326531,3603763709262125092,442478667788124161,815433012664598789,110361280632326180,218208068331176711,284805154799617,510314137122200085,72960447703221041,446700792385381376,284790274392065,223812188920564004,2594074498703818753,72970343307871013,11683463337654035456,73749897051964161,0]

def w5_9 := unpackStates codebook 96 [285525181663750,338868624760115,347664717788723,73359634848613683,74365468964107008,90409542634713856,124186539841696512,4755802980344856577,13020417941962765,18295994852584514,815515819303835473,138856427182738257,5840694833686059089,3602880822985884049,217332857265258497,3674938416973479937,815433012664598792,11607183618996379669,231114045640737537,361135230150508860,73468279906435073,2594074499238597888,73599263958958918,446700793173844992,4337810871510302721,3674938411303763969,72881347290530517,32160775879865088,6219754215296729410,1306503706406481,4755817982645800258,3674938407109460002,3674938701244268872,354261787541986,73123239848656691,267175828011954944,14569989224845737985,283361322991875,357560322426931,73471720614068531,9593805548726333952,361584449017677060,2594074506723328001,73504551357383599,1513210625984299041,6346979254227632819,73468422075253531,5049954999686214144,217271284608794883,261]

def w5_10 := unpackStates codebook 96 [286985445509638,1513210595833413397,110924230585287551,4324329844214138115,1099441263414018049,74365468965155584,4041136245015192576,374365107754449923,86131347373096961,286998909374720,90956048499736882,3674938447994555136,321079474138625,83935618169747763,136571438815261440,3674938407176568833,2594075164589172737,73471651890662408,810929412769534208,582090256334456085,859068274594283788,859349700984505092,859631175961215748,131173936234038020,217321771781981186,288798690621456645,2306407892003062022,288089830326531,16070557613464683541,8156863355081131011,361136805598593025,2595484149402894337,361136844471402497,217306385128751105,1516305703887962113,89002167753638660,374643198344377088,74365468965732466,586593855845311488,73468383772803340,73468284836709888,72906447109948928,294153445307524096,287191578262531,290490113145139,10882385553966439189,590815980494717958,361136844504956929,433473669701173249,73468275024265217,4762276252004652288,217306385162305634,1516305703887962113,4828742807907039748,17092005016106106881,4755802328345346306,1951466017967505423,866101892067951875,361136844555288577,361136844572065793,361136821486616577,18088144957812703233,145804042315170827,10742492490558079661,16974860]

def w5_11 := unpackStates codebook 96 [288089276350982,1513210587260952341,11607183618962885792,270239067403387916,291786286950318852,217312576592150787,72906471307018241,284790903608576,1513210600145222677,13120393110939241650,193114923784864780,291814874252641796,290203780832625923,3674938416990257153,290490113132455,506268020180600115,286990318698756,1513210595850894869,14273314598399773887,121338804723450892,289604855880812036,433473474531426566,73750849814593537,288089252041984,521033318880314916,72903874997911892,442478667785053184,218148480307888129,73468322621227009,286989930403072,1513210595834125845,16507100013542180068,314712113723868164,73786392747966726,72906472313654016,288089308534016,1513210587310710805,16651215201618035453,353555660509938692,506274617250350596,73751228844081411,288226670690816,284790907671819,1513210600145348885,16939445577819882730,479374975099601924,217338264456200643,72905107168362497,2594074497827021824,249707886777926893,16295149356132270081,72937357959037699,241826587430236928,3540955211419025409,72907444115759619,2594074497873814528,280107184262678188,285169252565251,216928301220955699,6279143784860286977,2594074511502475523,193975841389217008,72909381145985283,446700792390165504,284794770685953,14061363940902999332,218060798197564161,288948289273857,122216215002666291,230528012271157249,420612675668672626]

def w5_12 := unpackStates codebook 96 [108368978497700358,5867716795678709585,5860679558777340362,5843791059654608345,412714883721282129,12124348052732985856,12196310748292579329,6936106384278814721,1071207794295310,4755891649924687938,4755805399498622400,11475734947629629930,15939083512909529089,289030679822598,2044408830959738931,74018242318582272,8012748166434140928,3675035437385187329,502489274952712560,3674938402093072385,18172869274664698221,289163823808774,6147789872229844531,4755899347870226769,9642718355652623,72555891848748866,9309784859028566784,4755802401359790338,3674938415246409743,367455927075997,136289963837874995,16447708930864513025,569215078524649479,27938590490837504,1729419859583836467,217569316736343091,284794837794817,17952474018951264292,217202079616271108,284786382077953,18168646801065048868,216964585104671492,284794938458113,9233505140361985572,73020920842748677,281233084169728768,72903879292879107,2594074497787700224,216606144314016639,1]

def w5_13 := unpackStates codebook 96 [4755802319353217542,1599622297045630991,2597169616453369857,401720866876264451,3674938419574931457,73649905918346663,11255339898049147648,5836666372058251521,3040774177727918873,105046241980841985,10318591175562703616,3674938847273156865,73171618360264116,32144282754626304,13565405052205609739,137713832054358021,416655533326352896,183312777738404352,5843228136069677568,422020070484542938,422301574111950673,4758900232673228369,5849983823932164950,4758900571976388888,4758900456012055260,1824242352202582869,792731610045094210,792723913598570291,403675570774579,7864422943947760651,321083769815041,397142741035571,5843139325006971187,82202787845645323,1516305842129871144,16579157607579913445,132316328815166476,72956049656709920,446700792385381376,284782087110657,337550087291684,2594074499760461067,73002229145076512,446700792388330496,2594074499307798529,117414647723917999,285147777728771,208894015154900260,393642946593027,5837497795266806579,1659221]

def w5_14 := unpackStates codebook 96 [1044549000430086,2468535899047071554,103638866546602752,73802519015142144,78306118640874240,194257316902679296,285237972041987,1955688142531067684,373847442325763,82246768309418035,7436287414059479808,879046357270331393,17668465769164505089,283369912926467,5843139325006971187,2594499244447564268,792634852972235782,74365468961756196,75467334214562304,879046358290932736,1513210627745906689,12688047529531804903,217338264456208385,2594074491708702721,72941601403634326,215632969153511470,73468422075253508,86412822208590592,219805658730528796,217301512756396293,283278915665921,354261787542835,72883546313787443,216963421168546304,3674938430661329157,217312877242941441,72906472481423361,284790908196096,1513210587260972053,226305885620929447,217312894420451329,72906472548532225,284790803141888,354681607644316452,291870949345658372,73751353398132995,446700793173844992,3674938520103026689,586593856598835461,225181721182601484,4755802318969241601,3674938402747383823,284890079691030,932549734831293220,289519093973844740,1513210669653033219,17515906330072976626,11610302929122427660,216898614407004929,1125350899713]

def w5_15 := unpackStates codebook 96 [2594074498938438150,86134796027233865,209754932759638784,3674938406606143489,355361299169760,89002167750531635,573735062995284736,566400221165263185,72821973664809472,92098392498909952,4770156434642055936,11183282305046347777,3674938641114726658,3674938430661329216,283563186454853,11457495002117211699,17242542592622594,17600630801630768194,18577382457868290,9390338724246651612,362251852623728897,3674938417023811585,9233505141150187817,577222868480361735,2594074506723328001,75444244472463621,2594074510719915264,72876949244020227,92098392494519040,3170871687755870976,5849894724453155328,3674938855110476162,13052557625160368389,75444244470368258,286985637205248,1513210595834132501,18020309488371961081,935364437370668044,291885242996818692,217312963139207427,72906472816967681,284790754448640,1513210587260976917,9373398203787120000,973645034203317261,289618050020344580,217313542959792390,72906475081891841,284790918354176,1513210587261011733,9877801362052615560,975615359040291853,289288196532011780,217313573024563459,72906475199332353,284790918812928,1513210587261013525,3536733086765285847,1809326866897634820,792706102956459556]

def w5_16 := unpackStates codebook 96 [286985647620614,1513210595834173205,235915612919301212,3674938610247008257,3674938684064399622,73471720610136810,2594144853839393536,220002471307709448,433474415129264389,72906428558671873,86412822190895872,4755845191316013089,72906445738543872,981526334087967488,288688962694873860,27590058764665094,3674938416971559189,73751215959179592,3761350118180332544,3674938402327953409,287191578248071,326773996865331,405938834049075,2594498145534607667,21393416785036550,286470160252993,220011267400731699,361147397792858373,72906475635539969,286985502659840,220015665451172147,16141748449010778373,3674938417776427265,1526438803852493064,590815980494718194,288090116915201,984622605522765348,433556216724129027,3674938610247008257,2594074743430709510,5836666431332222214,12615989935645139998,271083492333650701,288956144020424196,433476502483370246,1513210625984299009,10742492490541237940,374643198340498178,86412822282698753,73468288731250732,208877522480804608,12826747708689679876,210546735733343489,590815980497862657,73468326312214529,286985502921984,220031058610030643,433162518899196165,288083625115649,16151034168053248804,433614555265172237,288080605216769,16799553631036499492,218068494778959117,1]

def w5_17 := unpackStates codebook 96 [284833289077254,17159840484534644004,217268050313937677,284833358282753,17303955672610028836,220097093732205325,284833408614401,18384819600359290660,73865345772881412,2594074510739186688,486428342191784873,72908075475927299,3674938408389583872,72905872157704454,486709817168507648,2594074511502475523,455747569730323843,284797220159489,9954081080741192996,217204278639526670,10026138674832539649,220269717057766158,284836042637313,4294692435089444,305883275943219,10458484239006795300,220274115104277262,284836109746177,4762927141379851812,2468535579546091535,543865730115187456,86412822517579777,284836126523425,16583379732231263524,220278513150788355,284836176855041,9449677922476398628,433106580892878340,288088222072833,238730362686426916,73802519247192065,94068717332607744,2594074497854678016,1052755995333428616,72918087044694275,6431797780188570624,73802519015273216,2594074510695605248,1053600420263562910,73748639230460163,2594074510710088704,186376017018225046,72918185828942086,2594074510708384768,180183567530591106,288188614574342,73808171168259379,14133421534999028736,73787280447309313,284456541311232,181044485215159603,14637824835027402753,362201275040860166,1]

def w5_18 := unpackStates codebook 96 [287036187869702,15214285445594008868,364461870947566862,288080018014209,364467368507868467,288095838928897,374643198397635620,2594074495668125730,134303146326691549,288338938429702,14277536723067186212,433380359288194563,284837602918401,9642716992776996,74365468961519411,2594074519351338009,1076118418400544469,73749541173592325,1077525900658291456,73752539060764933,3674938421243159552,283361324630277,7360007695426104868,736695121084678,359759345698867,2468563381435566131,2594074506603013120,330491205094213336,284465129586952,17952474019035273508,17006069535616337166,5836666238914265346,74210656850690585,1079214643144569600,73472502898098437,4862238330139783936,17092005016106106881,5836666238914265346,73653204455408153,1079496118121280256,73481445020008709,2594074506603340800,1122578282232908547,3674938462373609473,76447063499411351,12480319014111556352,4755882979241231631,3674938425279184972,186674093385318780,73624617575579649,13489125313463595776,283172344430863,298784550560322,8228695544269566771,5838316931429515776,1623162631438873,289120874144322,17233203]

def w5_19 := unpackStates codebook 96 [298792335442438,501644483609215283,3674938463128584193,72518508453367749,2468535550090949451,14497931629794112256,289150938906895,1138059405952010803,6219752564774338561,6431792626597451089,4755891649925562880,15002334790668124194,283223884038415,122497689979966259,3674938463548014593,76532825406377948,10895051927960630016,298964939178245,1148755455067025459,3674938419474268161,73157324709103001,11183282304045167360,299063723426053,1189006376736099123,13128837344573718529,287656290287874,5332712977617473075,1196324726177219072,3674938466769240065,76732936522630121,11471512680416490240,299759508128016,1200265375805121075,3674938402126626817,76753827243558806,12768549372947804928,5836666505202237712,4755817982651351577,1203080126129111122,3674938467171893249,76760424313327796,12696491779062903552,299853997408515,1205613400362629427,3674938467322888193,73642209336955069,13705298095408034560,287673470157072,284679877955394,1207020775246184243,3674938428131311617,73646607383463332,73051771595014656,14353816441936229120,285779389579536]

def w5_20 := unpackStates codebook 96 [299926206808582,1210398474966714931,3674938467608100865,76797807708672210,354044660691712,10178725944925181521,9642717231579140,1214057649663957043,3674938467826204673,76803305266811099,16011141104810144512,300025796100368,1216309449477644339,3674938411303763969,73647706895093986,32091262053601536,300047270936898,1217716824361198899,3674938407998652417,76816499406340845,16875832233266066176,5227100608921872,1801925019121886786,562459579489830722,14934527150004519424,90635023908208647,5836754266639894509,1505417325502862547,9318235522047732561,17677004918396244225,17532817829541073154,5842557747807801607,1512172643574420722,1512454135429027153,14722572314890204753,11335869572849750273,17672696680917586197,18321206267655356434,9530179845259132946,10827216538126385171,11619850072744919059,13421289864100446227,4780097116439707653,13133061118287151528,12268368342330507267,19]

def w5_21 := unpackStates codebook 96 [5536062571282950,4755803032978874946,4762840959656395940,4755806211247440359,4755822862837285535,15727148655318143924,5843228102234344967,1422365625150226969,1424617424932061696,1618764589318656,2212500864223810,2214699887483970,1073406817853506,5609991792880194,5772719514043458,1486260553532842562,116884683448664576,418344383507022336,440088360337934,1219405674221464371,3674938468144971777,72821973662634222,466476423270656,5837088776941291571,466476822757834,4755817982645610818,9318229109495758882,12124280982550040833,137432356658216961,73332147060097536,17380235391531954944,300107400478992,135727013885440819,3675045333392490497,76830793057505524,4770156434895024896,5837169043140837377,4755817982651941401,3674938468312743970,76835191104013256,4553983652781699840,138293281696055297,4294801151347793,300158940095042,1261063970774646579,1174693675009]

def w5_22 := unpackStates codebook 96 [285782879502854,1261626920727211059,3674938412310396929,73123239848644995,12912664561190253312,300747350606083,1263597245565077555,3674938412327174145,76995719801672074,11183282304280441600,4755803105986085122,3674938470879657999,74202960267121041,13128837343304889088,10750937118828527873,300816070082833,1824264960721631539,467575909759554,4755817982645626690,3674938471030652962,77013311987713007,11399455086395273984,285547461345553,300863314726722,3675035437379954995,77032003685388707,181044485142950656,3674938471366197249,3676054748898853508,77035302220272046,12696491778844734208,5836666492317335825,4294692445962777,539044165576770,300927739241026,1275419194586935859,3674938412360728577,77040799778407370,13056779749038306048,283361322991889,255072404010809139,3674974963222249473,73125438871900600,13345010125187592960,300966393938193,551465554486470195,3674938428332638209,77048496359802283,13705298095611130624,2196859447673105,4755809793250193986,108456927834926337,31051320585705041]

def w5_23 := unpackStates codebook 96 [128916673255440902,129567916160052049,119417959390255441,124484507535819264,137150881453392384,4755817982886691328,16880054706632655336,112662559026446337,12192088620814775040,284701352788231,1279359844260888627,3674938471718518785,73333246569550275,12336203808890958592,301026523480327,255353878986862131,9093612079306375169,1282174594266038273,3674938471886290945,1633058237973665,1284989343795106867,3674938472054063105,73127637895156183,15650853134636954368,301103832891665,326848523072035635,3674938428533964801,77085879755149788,9958303205641040640,301125307728132,333885397489136947,1288367068752719617,3674938412394283009,74228249034559970,16443486669054882560,301151077531921,1290055893375903283,1824239329517699073,16731717187747712834,284465129586961,1291463268259457331,3674938472439939073,72825272197517816,14137643659586974464,302087380402439,136852913792401459,3674938476030285057,77344264987677382,16011141452461912832,290027112235282,33286615757786163,128425157474648371,1425180375185244672,1425743325138797056,0]

def w5_24 := unpackStates codebook 96 [4779807947729666566,4755806215542412254,4755823137713558512,4762927149622558781,4755823150598460404,4755805408088560630,1439535707398865810,6137352960301875712,772140631884866,5814500956866626,1007436118997826,468675422628418,5821098026642498,5835391677804354,197701205810860610,197668002442720014,5923093328115020544,5346418450981014272,4396225939131548245,10674150142488949504,287036928163843,9233505140396195620,578390549829059855,290300532883457,16006918979960888612,433334179799828486,287039209865217,16078976573999384356,362223265273414918,287039327305729,10242311456976986404,578398246410454287,290300650323969,9521735516597707812,578402644456965635,287039545409537,15142227851506327332,577752833084950018,290294929293313,10962887397306509092,578407042503477252,290300801318913,74365468961831716,2594074506614940672,331335630024213381,73763723155603718,2594074510740104192,5350928715603838559,3675021142287729152,86413145374989317,500220617311780940,288605226402054,86412822245971748,288095956369436,10026138674829562404,103356446653089281,24130304]

def w5_25 := unpackStates codebook 96 [3674938864436511238,3674938490790871302,73754089543966977,2594074510763566080,501909465910871798,73472631747117317,374643198404797440,3675035437385187329,326773996847542,73869743819393075,3698951729413698304,283563186454792,2594122047349719347,111503673213126393,27657589290434821,90691017610748467,552028504439927552,287040300384257,11755520931723147812,11475817611757946369,14421768454999834625,433075794567300623,14349620701008429057,434310546125293059,3674938423046832129,590816329410281733,3674938406287376385,503317044004585473,73754128198664453,2594074506469188608,95757567192453382,15722910728420930304,283348438089999,84780043100193587,16803774638971171584,285349892849922,325441148187497267,3674938402495725569,74180970034561689,11039167115955680000,3674938563805315329,3674938520855642390,72521806988248198,102231491660886784,3761350118109229824,3674938407595999233,72585578662658458,90972492590494464,9814188017324602112,3674938628229824771,347664717775514,204125433225261619,3674938407981875201,5860679921260560645,5329177]

def w5_26 := unpackStates codebook 96 [4755899084613878278,9642718355652623,360858857348930,354261787559731,72882446802173747,9886245611332055808,284233201352963,326773996861747,181044485134916659,3674938406253821953,284246086254912,74365468961519411,255635353970488064,13272952532246921217,283365617959170,72824172685894707,327411473031049984,3674938408065761281,3674938842978189610,294888159642787,1338469589369335347,3674938406673252353,72856058523091955,17596408173393490688,3674938847273156867,353162275914374,197370033784156467,18577353398747137,13200894937097450254,283369912926469,128127189513328435,3674938428936617985,5496742095326465,1000839049304130,1609968491098946,4755899346506190658,12628656316345352290,6936106387365822483,4755817982647812608,10394870914591358989,14430096180732100611,20901717424078849,1004137584250690,4755803990749358146,11547792414114709550,14213923390330372098,4414090600735965189,12457466785251840,1006336607436610,740254793578562,8514]

def w5_27 := unpackStates codebook 96 [4755838594294481414,13493347522260893724,5494954502312296449,831514266190336,2230093049088322,10759381263937872450,5837468108801855747,420331211614913430,5843228472704735057,206128777557770971,421175755809144913,5857865167198722129,5839850410517529592,275653070347634141,3409509422207459153,1824241442839765841,9390403595533359185,5842763356512538881,5838322429227762051,112960537449530077,6215272855010253393,1029989873719385666,4778672208409139521,4277101728501354,3606820635043040563,2464047340532727890,116867151047701248,114599958074372864,3602881085731504389,286980137287681,3674954072076696130,344366182892187,74219452941535283,2594074506617496576,383971450669043670,3674939118107853057,360858857308855,290490113148723,12908442436330029092,344366182892801,306]

def w5_28 := unpackStates codebook 96 [290282696606214,13052557624690862116,3674954072076649729,3674938641114726722,2594140460725305608,118259072654181509,73467722601136389,4294692450025984,290490113145139,374643199303785252,1801726834642255873,6711489349068229668,13124615219198296325,1729383575465298946,9449677922510078244,94036986096059664,89002167754765056,354103511560960,486268032063313,535745630677314,10394871037060714306,5130444406011396097,4553983653607309313,3674938406639697921,344366182893471,285800864419650,290490113146931,285371367690050,3674954072076680755,2594140460725305669,1192367583782044828,74313444609753349,3674938402813060096,73470041883476232,86131347257435136,3757244537390179328,107243676129369093,11764286234594194176,2594109674399727879,11690258315719280036,2594109674399727879,550058179602539269,3681975281074241537,74207358313632170,181607435096371968,3674938428399747106,72589976711266744,9453900047386292992,3681975713100988690,72825272197517956,7508345008362500864,3674938475443060770,77366255220232867,2378238153882481408,27835715309824]

def w5_29 := unpackStates codebook 96 [2221017867223558,4762869150715780418,4755809892034417827,4755823979527143867,1036778111625134179,3675046431055482675,9814203832443935757,9291462520873218,4759742139647271219,9626284837703179,1015874196554138136,4687684688197589058,14497958013741052686,9290083585628161,90674525473163044,3674938838886907937,4117443568480559361,74311468924805377,2773412528972182272,18296045305004033,86412822346629924,3674938843198658560,2600828931690995969,2017950183149273527,3674968089642411008,394943717769700,557376528997190451,11759743058037637121,289984162562308,105046241423375923,879046356657582848,4762927141383962738,409320691805061135,3674938419893698561,9289992786477755,4762869150714808898,17816803100850258019,2464328814821572611,17231913570941474816,75573986842446850,4982107092119401216,3674938842978189671,75438283659682049,284481485546496,4395850786400618291,3674938558700463104,75474877267590401,2378185085309419946,2594109673674384384,14411839865009930534,3674939199712141569,9292600687206717]

def w5_30 := unpackStates codebook 96 [27869037778436614,257903646463435059,124748390292144640,119964870443283200,1638698382787575,12259119303229521188,361147470808219649,73468326396100609,286985650050304,1513210595834182677,13985084222247996863,483597099750195981,290490113131779,1513210595834184725,14345372192437636549,993066807596483341,220054148354213123,361147561001615621,73468326748422145,286985651819776,1513210595834189333,590815980494718647,73468296314552321,358622210090873600,220069541517003784,361136415561482501,18380597458615074817,74365468961735426,286985652344064,1513210595834192149,13552738658138194430,17515906330072895494,1005451706571752205,220101427354207491,361135487848546565,3674938411756748801,361147758570111240,285075972620289,73802519011263268,86131347252716544,13840969034289914880,9373398203786965254,9229283015711099141,252506191098348291,9152868143125758211,72906301402775811,284789250001664,284780127589643,4294692435073828,305883275943219,398028754057757476,110978196832322331,284890079691011,83935618171929380,2882641311610516224,217270185097183744,72932049732435969,16651227291917165568,452916327288734467,361148484420304897,73468274722275329,5202529830256136448,4553983653607309313,9877801362139578369,119699432886567681,3674974962798510592,3674938641114726728,1134727004480]

def w5_31 := unpackStates codebook 96 [287067049886214,1513210595834242325,4294692435198847,344366182908467,17171292134377523,1595400172374963492,9289795821895941,1513210595834245397,13408623470062338710,110924230585287438,287191578262531,3674954072076707650,2594074520092410169,366520002112979585,336463897362433,73157324709103155,90972492593443584,4337810870477468416,90650498959605761,4755803105987744000,4755803299259613609,92379868028862479,90691017615291136,187799884579943168,1099441264286433281,74365468965614336,420232486142464,91535442541262131,362016403491992320,127547746888581121,73466846426169605,2594074506393887744,2594074699625465181,3674954072076649750,3674938430661329209,9289795821896062,196807083831330852,73468296599764993,288312918626560,286985667876107,86412822749521173,1513210754833320704,444472125215016510,2597169615259828522,432805250282365960,104999400845803521,3674938550156662016,1513211077674926378,2594074491319939587,82246768309410940,5839761346968244480,321068520964854,2595640344238358835,287040048726017,10026138674813450532,83935618169677569,2245120]

def w5_32 := unpackStates codebook 96 [792634640556032518,3613012807316337444,321276438708636,83935618169677619,2882641311610516224,14133433973501608448,3027149179932706063,14349606407357267969,792634852972243459,83935618171930148,2882641311610516224,15574585854260167168,2595646941123642639,72590881204731905,2594074665359582208,195383263500501894,112310225709236225,18577520281714689,2594117370252764171,4837991907906881431,321276438708636,72496518220818995,2882641311610516224,865729222235144704,13268742496788348929,73642144912442640,2882591430440649118,2597169614453089280,11827578532303800220,3028007898516553989,792634649097797633,119119990260775972,10318591176238891009,2594117370981122305,9224818994176066982,9642825708732673,116023765515760435,3682063238516768769,14578433474177298980,5837171240345489665,188942277184209433,3674974962798510592,77112268034213818,1099441263456498432,16880054357660742400,1295966868443627521,3674938472725151745,119699541602599210,536845143196160,3674974962797636162,77276095266755209,8445093730856022784,3674974963222249473,77292587941171857,0]

def w5_33 := unpackStates codebook 96 [289991980941830,1340721389183156275,3674938475375951873,77305782080705182,16515544263105655552,3674939015028539649,77325573290000783,13417067719475933952,290005637398802,5938333658775734835,8228920948747612928,86412826058555432,1824239496967754700,5578105956847170,15655103090376436034,16447708874510827539,10034582926684979219,13925693008709287956,3678879725338689556,3674939075158091791,713755701477458,715928954217026,83935618171947044,2614097691801629440,86412822853124097,3674938551174430760,2594117370981122346,116023765514682431,1824239328964050945,11260317623462451,4117415964222680100,3674938576690217252,11260636054956033,13052569714671387428,108156914419960835,12047973433048498177,4755802487259136257,14565767266641838114,8431734814591232515,283124380729345,82246768309410867,283292605174016,3674974962797586995,283558891487605,2882641311603724083,116603208157708800,552574961744298496,136519259843995649,327687552106497,4982107092678063652,3674938576690217252,4395796361161746433,3036552310766707712,4395796425586261249,43984805962752]

def w5_34 := unpackStates codebook 96 [11260957590487558,4755868449367588930,257270229808185770,3674940311028511488,4406811817843295124,321084760329728,2595898665046376755,83886146757918721,1516305703939216640,86412822850175395,288088271424256,3674938846508553483,313386936762369,3757140083785540619,397156230561793,347600477749555,3040774178304500747,86412823910088705,2597258769339645992,290425873105193,83918025985893131,18577546048971776,90393049966387979,4755845191903218432,792634641329949440,20885270615097636,792684330998051339,792664539970677811,183521899748281395,813816773190227777,5849983509125466945,9462461188614980077,13048337219017658625,118242580633814273,361019235616498693,82196285599252772,558220953929790208,3674938403586244609,82199614198917121,11260635477054720,265735468315312420,135958001503767560,11260317623452047,9017332358801693732,83882313917671425,9233505142274794496,2378221815267918081,72589912705876480,3674973584820011048,2378183792525836322,16803774777054536704,27867801666461953,2389199184781320499,7882554536693248,81909390040792341,3314944005650055208,294703538181376]

def w5_35 := unpackStates codebook 96 [1519964879241347590,582383821459816887,7882617902926884,337550087301668,8440602221273949208,204364182090481665,3674938419910475777,285826634219881,1072307311345971,18577547138705474,10471163051199975703,17816803218236187649,9355916257591299,863571825645986099,864134775588586244,900726522560971524,901007997537682180,901570947491103492,901852422467814148,902133897444524804,192535481156961028,72941601403634695,347458627767040,73123239848641843,902696847398155008,903259797351367428,904385697258210052,904667172234920708,905511597165052676,907200447025316612,908889296885580548,475699307727880964,911422571675976452,912829946559529732,915363221349925636,201824155388412676,13908804503559471613,13980862097597334540,14052919691635262476,18232260145835082764,294141355008198401,73125438871897347,91535442541294336,14125003669590320128,11602961494345712652,14485265307402437638,14845553226052469772,294141355008198402,290490113131779,91535442541006131,73468284850865664,1082274601195472384,1951466017915282432,5982009584917742851,218147367658979590,5982753915735638317,334265023725827,432346690834684422,1513210741862424839,279809216812745591,72937293534528335,2522300581533777933,2594074498992706816,236805208003386627,3674938520052695041,217725310064397569,284781432799233,3698951729413575460,2594074511502475632,238448887709499865,102794442972463105,0]

def w5_36 := unpackStates codebook 96 [2594074511972501254,133458721396426121,937228123051655427,16011141104553243392,5836666410712957185,16083198698591892249,4755802474374234369,3674938402512502818,72586678174286246,115742290541032192,13637462771975258113,9746352555818090501,9962525350414123010,1095234528134496258,3674938588822511104,324574973591960,85624468029941299,83074701135524608,2602517639333156864,72993368629650177,792634648140516096,222109045409138965,792634852972241965,337550089266980,3468922901768250379,11297486875066369,438819545382846530,5702683032508630047,330966488842499,334470578251571,2522353341414087475,937033513212839424,286986814359040,10814550084579184405,3243459246398178049,287140642554117,3468897668833599524,9852745775317253,2598014091729571138,3174194566497370376,361232477236249088,3660309172587777,432346685269171206,432384051480101552,432346869948219809,432384051513591025,1595400232504591437,3459616309015216389,361135234193817861,2090516589160959233,217725309812736261,361134422696657157,3682063239036862465,3674938666884530503,72979341616611592,374643198397719552,290491544436737,5332599508893296179,2594154963977126400,73471720610137456,0]

def w5_37 := unpackStates codebook 96 [12255701965359744005,5712276267328406275,330966488842499,334470578251571,216692941310329139,4755803303554580741,4626041247729123362,11174838054822281217,238432395035214606,4755802328345346310,9670072829327114322,5857775745476067586,287441295196463,336450575205924,9877834343072878613,236743545174950661,2594154805920996865,1521654007566500102,590815980494717402,3674938407193346049,72589779744603393,1057524577799844608,220304837005346051,361134139228815621,3674938403535941121,73466670332510530,286985666565376,1513210595834247189,4121638148482728576,1513210596154408961,3244320164208050981,3664679304167425,373838351507662628,73507857845518364,287140069774592,7355785571329256213,122183229653909925,73508004493853997,1513210595810550784,8945274815783563011,84726816157204781,2594074652406653952,84780043100067122,2824601395680391936,86412822953787393,324367072624675,114897865610692132,11975915839060901889,3674938602460020993,938157970586346241,590816032012317440,286979197763597,89846593238473041,74365468965614336,401985850184905472,73482437157454085,5836666238089962496,350963677331916,361859326924621875,286996528627713]

def w5_38 := unpackStates codebook 96 [287621830083590,347664717792051,5837169041290102067,4762927149085688299,92379868028862479,90691017615291136,3682063230814860032,73099050592830443,90128067660952320,3682063230811255552,2594140460725305669,1145361262671364504,73482462927257861,2594074506618872832,134866096282338713,4755803312144515333,590815981487718434,287041072136193,11107002585382385444,360737825064289541,286996646074113,89002167754762020,4762927141379977984,16735939230793990569,2468535553977614337,92379867480343040,90691017615291136,88157742824370944,9642716996580096,74365468961665075,73055070129897984,4395850786404643584,2594074506629030912,1191523158851915910,1657611730500452613,11899636171338648868,2468563381435565313,590815980470022912,286979617193985,590816032034430756,286980607049741,17171292134377523,10674657021154140196,287191578262535,12331981684027206180,90969348654564624,11111224709997015808,3674938653999628546,287191578247916,4762927149085709649,92379868028862479,90691017615291136,0]

def w5_39 := unpackStates codebook 96 [3674938666834396166,3674938671179497785,3674938692654334216,20830466831614438,8521373635024272706,364980840440672768,286979432644609,290490113146675,2594203411208208691,10971652700210528654,2594111873422983431,547226937731384738,73483390640193797,370421219695797248,74201860755493261,1081570016079528448,14353816441953071872,301073768120593,123905064862987059,3674938475275288611,77302483545821847,12912664561209979648,3667752602566930,1115188650574131,1824241438544634690,5549518654518850,5552817188486466,711667491199298,1099441292775135569,5593500964700695,5771620002414914,714966529592898,4260826838163507,713866514434114,811226277150204482,801763256451598,1747974998578377486,4692277020993729294,9223386549735801367,182996337537008136,10390664158479266560,9853033540091905,135710521780422436,9853007768325377,4755851840728337730,3660290451574272,266596385950875428,9852969113619713,73100086183202611,2964509848100864013,9852999178406413,587270180]

def w5_40 := unpackStates codebook 96 [801548406031366,2211401351464770,1008845018481461826,72883482392530739,357374349279245,197072066703344932,128391077185987329,1075605843821056,468675421453890,12457467766298931,951103961639847731,182962669907608530,6851397802302579712,3490312800973199366,73466670080852229,118789044272693261,287165910417409,73466721872118066,73508004493865472,937062237925880320,360752119218717184,102214998984622081,3473440923881439245,3602880823690526721,2594111872653590529,2522339202365718825,3715250377532160,1513223772882343198,3248502847968706957,101055168816153878,1809393718617256704,123027654584305700,366523390827364613,284245316861953,9289992786503731,2464328918452666434,2600828790177536000,1729383575465298952,370421073733228053,9852942739899010,4762346729432875074,4117448944927312670,2161728955615150081,118524183788486180,1517176796619997445,1733097610165683485,72588679660508430,373821859369661184,74217253918278115,866982511241147136,75444096748290049,9852731800229120,82190843540268068,9742130845241581859,714825147621634,27922200866753075,582387120533087262,2387753481569239308,0]

def w5_41 := unpackStates codebook 70 [3674973842398315526,216691777372006945,216692876883600389,361219282308246021,435441794121990505,432346685969203633,432346685868540297,432389549071729114,1947244039225279359,371305076717071619,2594074507159535617,2522353341414146565,88141378979050240,2161728942494785024,1513210729690039046,10166031738860929419,2608428613497783553,86412822853124097,115973195983814696,3248502711119970305,116023765514682373,1824239328964050945,74239244150843955,2611845891987944192,1513210729063514113,3674938402543043039,108092056471077162,12047973433048498177,4755802487259136257,3674938403586244642,327929946974209,118524054958901284,360816925477008645,11260317623452047,3674938402358505493,3674938576690217252,74241443174089103,112050131146191616,108091978811974401,9852878919312129,112348098713430564,11297486874354433,16790131013903818306,715792978214913,74332543727969060,4406810722936301603,7882553565185536,439100968668571398,142407303429]

def w6_0 := unpackStates codebook 96 [73468284670346247,361136801899153152,217300917652226049,288802702136180997,146516551535756547,615030520711283460,9945918306450080770,504404279302554120,286985486993547,73468284670348295,361136801899677440,290202916454072321,73468285256990979,616437895595049728,10306206276639720450,504404279302554120,286985486993552,73468284670349575,361136801855047424,217300906361159681,504404293260935429,286985486993555,73468284670350343,361136801900201728,217300917920661505,504970321699275013,361136952080139012,12035307058627805185,27304193777992196,217300917937445217,288802775150625029,146535243233428739,619815595315364612,11170897405094855682,504404279302554120,284790809035734,595319580122088485,217300918021324801,288802796625461509,146540740791567619,621222970198917892,11531185375284495362,504404279302554120,286985486993569,73468284670353927,361136836145055488,72906447114338305,2669333856792032000,73538636221252356,595319580101526272,361136804643340289,217300918138765313,504971227937374469,361136952080139012,217300918155542529,288802830985199877,146549536884589827,623474770012603140,12107646127587918850,504404279302554120,284790809035735,595319580122088485,217300918239428609,288802852460036357,146555034442728707,624882144896156420,12179703721625846786,504404279302554116,286985486993581,73468284670356999,361136801901905664,217318484185907201,217306387561054469,286985489285121,288983636106086467,2090519144565900547,3660296556118277,73468284670357511,217306387270207232,286985489285121,73468284670357767,72909724431222272,72906447114338401,90634946879894528,2666132100443612416,74383061147779844,286985468454144,226587360631142437,12949236203195397]

def w6_1 := unpackStates codebook 96 [73468284670358023,361136801902167808,217300918423977985,504968917244969221,3891959059938607876,17168566208849707009,4827860077270532354,504451542196158728,286985486993589,73468284670359047,361136801902429952,290202908300345345,73512265722102019,17096508614807598080,3746996024967692547,368507919135998851,504433948973334529,286985486992870,146570427605518403,628822794570105604,10306206276639720450,2666132091867431426,371635568050948,5908737356948802898,13476740414363074588,504404279302554120,286985486993596,73468284670360839,361136801902888704,288821995297439745,1163060118541313027,361136883964904194,217354770066113060,217301375317987589,72906425630856449,1163055720494799381,72906507812930306,1460315273264628260,72906426208551938,73467237001134177,505005695016637732,595039221823242500,2594360371138532609,73468486516672258,6995498993161668674,290223880944157698,4756088191992463619,72909724291760392,73468284805382241,72906447114272865,3747101547000103009,2243930957042155779,202420092301017860,263218687270520067,225219565414580996,235880583155220741,4756217935150735617,6989874977199685938,4342033407371592192,1122093785345]

def w6_2 := unpackStates codebook 96 [286985486995719,2472758087271913825,4755907864638390369,6989940947897352519,17096227552084574720,6989931052292702467,595038517399142912,27304469712625921,362032896774308162,3675026361761685761,7423395637510604054,6998876678913540609,2594180042490131200,226306297904300827,83952112454673413,1513316299244175457,3675043952944022276,373854845792224551,6999439367706009857,361136801902954240,217300918625304577,288802951244284165,146581422721795331,425597861385011972,14125258760649901058,504404279302554120,286985486993605,73468284670175495,206610329504334592,150307641942541367,217339363967828999,1585268203829854469,1585268189871473404,14269374000198386436,504404279302554120,286985486993607,73468284670363911,361136801855440640,14629661918969921537,504404279302554120,286985486993613,72906447113148423,4827859921578239232,288798458708492552,5836702852654892291,361136801834600192,5836701405338140673,361136801903937280,217300918876962817,288803015668793605,146596815884584195,635578194011161348,13981143572574045186,2666132091867431426,361189569741536772,8877720769887666177,294691463495941]

def w6_3 := unpackStates codebook 96 [73468284670366471,361136801904330496,217300918977626113,288803041438597381,146603412954350851,277260548658496260,298644954635568898,290558832608515,73468284670367751,361136801834665728,22799735127736321,73468284670368007,361136801904723712,217300919078289409,288803067208401157,146610010024117507,638955893731689220,16142871393711883266,504404279302554120,284790809035675,379146799048492069,9818691617031389185,288803088683237636,145432433070769411,361173077067105028,640081794980390913,12612049285853414402,2666132091867431428,640363268615242500,16431101769863595010,504404279302554120,286985486993638,73468284670371847,361136801905772288,290202916554735617,73468285256990979,337777668651500288,1103944863038243842,288798484478316800,361136887655630083,642615069770785537,17007562522167018498,504404279302554120,286985486993645,73468284670373383,361136801906099968,217300919430610945,288803157402714373,146633099768300803,120197511653950212,3681129749801010185,504990297491833604,361136952080139012,18092648557441122305,294422830018397186,2955825905060355331,11242987980123734017,286985487097347,1585268189871473174,374643198384145156,288775742224269313,217300975533229315,2739599264408666373,645148343223320577,12828222067967198210,2666132091867431428,645429818196034308,11891473345474135042,2666132091867431426,217339363967959857,2666132114398773509,226587360631128754,792634921691712517,361134602464640263,73468284671229953,4755802469307720960,217300919548051457,288803187467485445,146640796349695235,184655281320690436,298644954635568898,287260297737219,290558832617795,355142272781379,288795456455247663,259]

def w6_4 := unpackStates codebook 96 [73468284669969159,354042763428608,73468284670376967,361136801907017472,217300919665491969,504969020324184325,370707101288301316,4827859921581375489,290558832608241,374924673357677620,288803217533829121,17294544978306991363,150307641942606337,2739653122946564868,426723761295851521,595319580122088450,217300921913638913,288803793057874181,144893672373159171,217339363967828999,10763884590062970373,504404293262532867,286985486993798,73468284670412551,361136801916126976,217300921997524993,288919851647369477,217300887789699075,2594077792339105024,217321926383829520,4905827382042174464,217301039957934612,148640868135403521,2594078900458094597,1411991973660418,361155553935755330,230528018928509952,19494341299011589,1519120462259577109,361136947785303047,504976098313388544,201278798962884867,1585356129293370116,22799477492614154,5836666229536260630,3747083950431290112,2669227487799542019,2666220039862158367,2666220039862289184,22799477459125185,22799477463450661,8863984566772534323,4827947861003092736,90990086115557638,5836666475405922560,371695697609472,9660309418678625,360928001458257,22799478604103761]

def w6_5 := unpackStates codebook 96 [354055696290567,22799478469886033,4630545189759433027,73167289038471169,5836666252067623168,4827947861004337920,446982526116838657,354044103098629,5836666238431133761,29345967073735424,3747031457325973827,1955969961054768136,226587704144495875,3045278120925012997,11260386348171265,372957660225480770,73508073218572289,287179565715712,4755839693792477265,217300922014302243,288803818827677957,146802424558978307,688214014656054020,17295792898318730242,2666132091867431425,74383061147779844,73522144549618432,11260120107647009,504441645551518742,286985486993806,73468284670176519,688776964609688320,10378263870677648386,504404279302554121,284790809035705,595319580122088485,10450321465793511425,504404279302554121,286985486993810,73468284670415623,361136801916913408,217300922198851585,288803866072318213,146814519186883843,692154664330003204,11242954999132783618,504404279302554121,286985486992880,73468284670418695,361136801917699840,290202912343654401,86134659208970499,74383061147796224,591097455463449344,17367850493379870988,3674938416971383301,288798493068230917,3027829781925266691,693843514194264065,17439908086394586114,3674938416971383301,288803917611925765,145439030140536067,361173077067105028,11747358158421492004,1121037058569]

def w6_6 := unpackStates codebook 96 [73468284670419975,361136801918027520,217300922484064257,288803943381729541,145233421466141955,74383061147779844,151560011372380672,288815406532068103,284782371340289,3674938408448450838,72906507561206019,284790809040384,354042761249588,595319580122088485,90634947957817345,286985465046272,73468284670096647,361136801856030464,428975561109536769,90634946879882242,361136801835255552,217300922551173121,288799876047700229,290558832608515,73468284670421767,217306387241699072,1464562442633217,1000907768661315,146837608931067971,429538511058961156,595319580122088450,217300922601504769,288799884637634821,504404541245031683,286985486992888,1441593910202796099,216753414447629314,284791045160961,2666132091867431446,217339363967829023,4755802341498683653,4755802342441615361,3674938447123185665,288803969151533324,145442328675419395,90145659843576580,145796371419578880,74383061147779844,361136801918682880,217300922651836417,288803982036435205,145132266396386563,225220663315727367,73468285256990981,263501260148720384,145443428187047171,88175335006601988,146844206000849408,698910063771058948,12972337256043054082,504404279302554121,284790809035488,379147915521885221,74383076538515457,286985470027008,73468284670424327,361136801835452160,340592418422390785,4558487252208124930,699754488705187841,13476740414308549634,4827859921578230276,13188510039180050754,504404279302554121,286985486992572,1382979553091]

def w6_7 := unpackStates codebook 96 [73468284670098695,354042765656832,284790729480711,1523342578287645717,285882217136388,154248291584118805,72906507561206019,284803610514944,1585268344490309398,90634946879882250,284790809040384,90356989397370435,296996829604692736,73468405516075267,235880587443913216,3746996024887214081,288359809364483,355430021477443,347734225794627,1103972763061781827,360927578968576,354330507036483,344434902384451,290558832623683,17171360853869891,4755817983070240849,3746996009217228834,73471789329614971,73489381515674112,2378187799124853248,7436287414215652352,86412823893311489,73468280326914081,361162240847593984,361173077071101953,4827860081565499684,3674938550920423425,1585311054450131242,90634946882634500,90634946882253824,90634946882843648,86412968191144960,217300922786054179,288804016396173573,145450025256813827,73538636221252356,146853002093871616,277823498611917572,298644954635568898,290558832608515,73468284670425863,4828707632187377408,90634946884075521,361136801835910912,73517758433067009,701443338561467136,13620855602384405506,504404279302554121,286985486992890,146857400140367939,17105668]

def w6_8 := unpackStates codebook 96 [72906447113133575,4827859921578239232,373802085155602696,217300922903494657,288804046460944645,146862897698505987,278104973588628228,298644954635568898,290558832608515,73468284670099719,374643198382191616,217300901478989825,371268810365206789,14125258760653045761,504404279302554121,286985486993861,73468284670428679,361136801920255744,217300923054489601,288798561787707653,3243440649172747523,504404280107598085,286985486993865,73468284670430215,72906447120762624,354042761331456,379146798025081893,362033994675650561,73521044035600385,145401646745203200,73538636220596996,4900662993039213056,120495479304946690,149768876882854914,1585268451813950212,298644954635568898,504404541245031683,286985486993873,73468284670431751,217301173202126592,73468284671229953,361136801921107712,288868100378918913,361136832190087427,73468285610754049,284790809040384,595319580122088485,361136804676894721,937035707981365249,146882689411076608,139900760023696132,1585268189871473140,294422830018397186,361171977555477291,288782339344367617,217300975533229315,361173094598967557,504404279304650753,284790729475582,504404279302554134,284790729475583,504404279302554134,284790725127236,284790725191702,284790725191958,1523342578287645717,72906426225262852,145164216658117120,288811012780524292,1585268182086582531,298363479658856981,217300920067686659,72906426579025921,284790728365568,1585268181298198294,150307641909051922,12548435941083317915,304878081724843010,72906447700099331,2666132091870192896,16974901]

def w6_9 := unpackStates codebook 96 [72909410674033671,3746996002402219008,72942924236653368,3113113246769230848,416728664244483,338937344236867,287260297737795,290558832617795,353230995393603,563232815672534595,3749334698447360,13281678441423318610,6989675682595995651,6998137535861950450,3678984702945878283,140740533604581640,288817515377918978,73468490794730283,146894783535727104,199854930063065860,1585268181298184694,230809485250462722,16647274553000591621,504404279302554121,286985486993896,73468276197403655,286986409743872,298644954635568933,290558832608515,2666132100440260133,792723695142503683,73468284670214151,216737879581067008,361136802125316357,286986143596545,130049135838823204,1585268189871342070,2676545557920678914,73468422075254019,361136801922615040,217300923658469377,288804239734472965,144862886047581443,2667297561257378823,286986292167939,4831799802402625618,288804244029440264,17582601631621514499,150307659088921089,361189569808509700,146912375726997505,716361512327119620,17439908086394586114,504404279302554121,284790809035433,230810601942352933,1036112526225441029,146915674256640067,717205937257251588,17656080868508369922,504404279302554121,286985486993910,2594074506705245190,287191578248962,357560322426931,1519120453669642517,73469521586881543,17314560]

def w6_10 := unpackStates codebook 96 [284803610514439,217300851348209986,1585268190676517125,3674938416971252218,361136836485054725,150307641945686017,90634946846393280,4827859913005278464,230809486305001734,2669227209298477057,354042761118751,374643198380941349,72906433156677633,235880587443913216,370759718953680897,3753751411124600860,288359809364483,90990084773636419,4342314470075941632,1828742928072376321,5207005741575049042,4774660035433398273,4126141688957829121,595319581116137473,90916422934528001,3617234932070547517,4755802327593779201,3674938417293295617,355361299170281,89002167750617651,22799614864602112,9642717231585617,359759345698867,350963252675123,352062764300595,354042761709620,17171292134393139,374643198380940069,321078922903553,11260386342939203,83935618171929892,217322871947604736,73508073213330733,374924673360606208,287166412366593,373838351507466020,504441645553680385,286985486993911,73468284670441479,361136801923532544,217300923893350401,504968255820005637,361136952080139012,90145660402270209,361173077067318016,371268810365206826,217300923910127617,261]

def w6_11 := unpackStates codebook 96 [73468284670442503,361136801923794688,217300923960459265,504970205735158021,361136952080139012,18376656808942174209,504404279302554121,286985486994048,73468284670476551,288795482211550976,226591763257689347,27304193781072133,72906447113025031,6989587742716077312,74383061151597337,1585268323048957184,9369457554149409540,504404279302554122,286985486994051,73468284670477319,361136801932773120,217300926258937857,288804905454403845,145134465419642115,5045198164509000711,286986292166915,73335514312280131,361136801836173056,286985875161089,759145708787139364,9945918306450080770,504404279302554122,286985486994059,73468284670479367,361136801933231872,217300926376378369,288804935519174917,145457721838208259,217339363967828999,288804939814142213,145458821349836035,361189569741407748,761678983581532161,10594436652791432194,504404279302554122,286985486994068,73468284670481671,361136801933821696,217308585393586177,217306387561054469,298644954638647297,73163990498346243,91553034727342848,73468284664485376,361136801933887232,290202917091606529,73468285256990979,361136801933952768,217300926577704961,288804995648717061,147103690744988931,765338158274773764,8360651237615666178,590815980545114640,73469376532447233,286990704711168,298644954635568933,73125507591374083,91553034727342848,3746996011006047232,7882686622402565,1585268203562991698,504404279302554109,285903127904703,354042761249844,4827859913005269526,298644955692269829,287191578248451,361416084706016007,73469594636255233,3674938416971392256,261775834447085829,17105922]

def w6_12 := unpackStates codebook 96 [73469577455188999,3674938416971392256,288805017123553541,147109188303127811,766745533158327044,11531185375284495362,2666132091867431427,74383061147779844,767027008139248384,9297399960108729346,2594074506402464262,145947004512568579,74383061147779844,361136801934870272,217300926812585985,504969037504053509,217352717004243716,286985489285125,290558832735058,91553034727050563,73468284683294208,361136801935066880,217300926846140417,288805055778259205,147119083907777795,200136405039776516,3829467062494037762,361136952097178372,74383072075776001,4990832816417817344,217300926896472065,288805068663161093,147122382442661123,770123232878854916,1154610358846161922,510337222537577057,286986023731459,357560322426931,1585268181348518166,226305885654418442,289018734947860741,2666132101245436165,73820111194227719,3678140173323023104,72906550779314438,225220663315739392,73468495710388485,3746996003543459083,288359809364483,347733437268803,1103972763061781827,360927578968576,354330507036483,73163990498361155,90145659847000832,595319580101657344,4827859916381421569,357629041902578,4395868378586331203,90634946880091136,374924673358902272,4827860347853472103,294704348406017,223813288432191012,416728395809029,288291089887795,347664717792051]

def w6_13 := unpackStates codebook 96 [321078920613895,11260386342939203,4755817983070240849,5130444406011396130,4553983653607309313,3674938412327174145,3674938671179497785,290490113131467,284345801587805491,13272952532246921217,2594140460725305602,2594074699625465094,101055168816153878,2378238153344955136,18236763745580229632,226305885654418433,217301766176243973,286986023731461,3746996011713889302,73517968817980711,222083906965681152,73508004493853997,370421073733231616,288805081548071681,147125680977544451,770967657808986884,12972337256043054082,504404279302554122,284790809035681,595319580122088485,504404704541016065,286985486994101,73468284670490119,361136801935984384,217300927081021441,504970102655942917,361136952080139012,374924673412169729,288805115907801447,145462119884719363,217339363967828999,2306411229209428229,361136952080139523,504404279304650753,286985486994106,72906447113210887,504404279302563072,284791211688955,595319580122088485,1540519144628289537,504976098312913668,1585268182086582531,451204392012744450,2669227208495857665,73538636217713412,354042761462528,354042761250356,345940490203497252,298644954635568898,145468716954486019,217339363967828999,262057584301703429,4251985187463955458,361136952080139012,774626832510222337,13981143572574045186,504404279302554122,284790809035683,5134948004511548453,4433575937]

def w6_14 := unpackStates codebook 96 [72906447113211911,504404279302563072,286985486994115,73468284670493959,361136801936967424,290202920698707969,73468285256990979,361136801937098496,217300927366234113,146651521000407301,290202994501289219,73468285256990979,246612761546081024,286986040508677,216737896760084235,361134671821537541,73468284671229953,9513572742222521344,504404279302554118,286985486994123,73468284670496263,361136801937688320,217300927517229057,288805227576951045,4180091450706429187,504990297491833858,361136952080139012,4827859916364644353,73468839559430408,14998420522323489792,780256332040438530,10522379058753504258,286989748402178,1585268189888123414,374643198380934146,217300927601115137,288805253346754821,147169661442655491,200699354993197828,150307641909051959,217339363967828999,4827859935536611589,5908725959481109505,144669353915657984,288813211803779844,361136802125316355,469789432732581889,595319580122088450,145139950042939393,288849495687496452,361136802125316355,783915506741673985,16286986581787739138,504404279302554122,286985486994147,361136802612044039,284790809040384,10327316899893019685,74383121265590275,361136801938933504,144669350375653377,288813211804041988,361136802125317379,147181756075802625,785322881621230340,16647274551977378818,504404279302554122,73468284670968568,2666132091867431446,258782156242092804,145951402559080515,217321771781915396,288805317771264261,147186154117072131,786448781528072964,1515179804012512258,514536261772837385,361137012578713859,73468284939665421,286985487521310,4827859913005269526,285238240477446,296996829604676404,73468405516075267,0]

def w6_15 := unpackStates codebook 96 [72906296822732039,230809485252637696,4827859926946677042,4827860158874911043,4312393605710085,4827860210414527058,4827860184644714823,4827860145990009151,285650808996160,357629041903683,73471789333545283,73489381515674112,591097592843416576,361135488116982028,286985875161089,3045277777931862821,510314304596279297,288291089875716,72941601403661348,284791212935936,294141355041693717,235915612919104484,3674938923779620865,3746996016109322546,73508073213330733,4842214028735427584,374924674283536385,4762927142721823489,92379868028862479,90691017615291136,88157742824370944,273649752476758784,4986329216861798401,10890830060901826561,73471720610137348,73489312796193280,7508345009780106240,586593993219047425,361135487848546572,286985874112513,3040774178304492309,16935505095568850945,504404279302554122,286985486994156,73468284670504199,361136836178675456,73468284671229953,504404279302558976,284790809035256,1103944863038243877,74383061151204096,1955969617542657024,147191651675211011,787856156411626244,17295792898318730242,504404279302554122,286985486993031,145202635140565059,217339363967828999,504404293260935429,286985486994161]

def w6_16 := unpackStates codebook 96 [73468284670505479,361136801939916544,217300928087654401,504970111245877509,361136952080139012,595319581149691905,217300928104431617,288805377900806405,147201547279860995,287675122796790532,1585268181298185125,150307641909051962,354042761249540,73468284670508039,361136801940637440,290202915665543169,73468285256990979,74383061152187136,361136801940702976,217300930436464641,288805979196227845,145953601582335235,830077402918224644,9801803118374224898,504404279302554123,286985486994314,72909724290572807,284790809040384,361136952080139059,10017975900542533633,504404279302554123,284790809035988,10162091088563864613,504404279302554123,286985486994321,73468284670546439,361136801950402304,290202920765816833,73468285256990979,218145344656836352,72906447114338305,6989587742716077312,13205398539499340161,4827860210414518530,3746996024967692615,147374170605421908,348473717766292228,298644954635568898,648944986917766403,504990297491703554,361136952080139012,4827966906719862785,354330507018722,360723600132606019,361134138945044481,3660295736459265,72906447113213703,504404279302563072,1585268181348518244,6224256164348299010,4827860377918265682,792634647686152454,230809485252822053,6989587743789547782,72539467899556438,74383061150155520,446982267402662912,11963530940535275781,2666132091869004291,74383061147779844,361136801950533376,217300909129400321,146650309819629829,290202994501288711,73468285256990979,4312284633125376,16948035]

def w6_17 := unpackStates codebook 96 [88104983458852359,127565339071890176,287067896545541,10882667028943149861,504404279302554123,286985486994328,73468284670548231,72909725113059072,284803613267456,1585268181348529942,514817736749548050,73468490794730244,361136952080155136,4827875645795139585,3746996024967692601,361162240847578390,294690643836929,1585268189871475222,1585268189871473106,1585268189871473090,1585268189871473030,2666132091917404162,530902488023500603,72910102717268227,3746996002906121472,72960516422697777,451204392012755968,3746996003596926977,72942924236653368,3113113246769230848,288085803794691,313648576812099,341136367498307,72539467893769539,74383061150155520,90427134820762368,7061999357991994112,5908804427158737408,7971460044947502,5431656027938422865,1036136194957708129,354042761250356,230809485248306981,4755802341498683653,286985959047169,2666132100440236325,16583661207240770196,5045198164509131522,336464315416835,355430018647619,287260297739331,7020655892739752289,466545123349017,5908739555971938898,4827859911717355554,4827860206119551304,66018]

def w6_18 := unpackStates codebook 96 [354055696288007,72791256056545091,90145659847000832,91553034727342848,391588868232659712,286979182034945,354042761250356,6067474602353870132,287067896545544,867000103427179828,73468279051845633,18385101058159813632,223813288432304897,73519958008529157,354042761724672,354042761250356,196261726065526068,883549956898750465,591097622912237569,286998908633356,75444111947071794,12472156222545994752,510595612132180994,2090571826651678980,5270618994762776577,2666132362382869763,354042761256195,937086272780961076,73468279066465792,2666132100444923136,226587360631128470,361083140434887981,286979400138753,366537594299033396,4827859922017583105,287179565695240,9941785749030196,14506657406924099410,3732842232283137,1595400223847887886,287097709658373,294691077821976,11098839862530016549,504404279302554123,286985486992600,73468284670548743,361136801950992128,217300893040050177,216931462685917445,286986023731461,73468284670106375,361136801951254272,217300889516834817,216733550592917765,286986023731461,73468284670106887,216927055713535744,73468285256990981,12179703721625854976,504404279302554123,286985486994346,73468284670552839,217306387221382912,286985489285121,92397568641845857,89864184870880000,17318656]

def w6_19 := unpackStates codebook 96 [361134254874280199,321078922903553,504404280007132182,286985486994348,72906447112999687,5908723832147158272,2473039211180065193,88175335011009280,74383061151662848,9882304961714729984,223813288432304897,83885054123573509,287140089173504,73468284804305671,286985486996992,73468284670553351,217306387241830144,286985489285121,290558832625731,73468284670553607,73468284807808768,284790809040384,284996849960515,284790722274571,2316257587697557285,252206136093115651,72905872426139907,7364511295007503360,336464315416837,355430018647619,287260297739331,1828744892411642209,467644629231698,13205398679785049938,4827860210414518530,4827860184644714823,4827860145990009151,4827859935536611648,3747061965600588101,3746996272951788806,73489381515658580,591097592843416576,361134255461368076,73468274052235265,2666132100441908480,83953210357974275,217322871947608832,73508073213330733,374924673360606208,288806172469764865,147404956930999555,842462301893493508,12828222067967198210,504404279302554123,286985486994355,73468284670555655,361136801952761600,217300931392765953,288806219714396421,145959099140474115,354042761249540,73468284670557191,361136801823262464,321078922903553,86134658622086663,130612085792260864,451204392012744450,288085000912897,73471789329614147,0]

def w6_20 := unpackStates codebook 96 [288089260019718,73468284670557703,361136801953285888,217300900371693569,83885054123573509,361136801953351424,217300931526983681,293299103398363397,290202994501289219,86134659208970499,74383061147796224,294422830136177664,73522143543237891,290202906790395917,73468285256990979,354330507956736,290558832621891,360768680113275203,3746996011331223553,361272192012452101,286985875161089,294422997455143717,269660724857472259,150307641942541322,847528851474285316,16359044175825667074,2666132091867431426,90708609796997892,217322871293756160,147426947163555120,734938860790022916,504990297491833604,288359809352452,296996829604676404,217300538067255555,286985959047169,3746996002434122789,235933205105148842,4827860114854903809,4827860188939682054,6989587743789547836,7084753068239774062,4827896536124838400,4827860206119551304,354330507018722,344434902384451,290558832623683,91553034726993731,111521266405556992,286999177068805,73466846694605122,374924673358902272,294704348406017,2666132100440240421,223813288432305023,82196204263309573,2882658903792435968,3660287161341440,286985446360086,226587412170745125,73508073213330733,374924673360606208,955607603142992641,90692177240391726,504417456349249549,286985486994373]

def w6_21 := unpackStates codebook 96 [73468284670559751,361136801953810176,217300931644424193,288806284138905861,147434643744949507,472604182495691524,379146799048492034,290202920933588993,73468285256990979,361136801954137856,217300931728310273,288797578240196869,73468426370221315,217300931745087528,288806309908709637,1297595274654450947,504990297491833604,4828707782431671044,595319580126281729,294690643836929,3746996011445453846,147441240815501573,472885657472402180,374924673357644802,288806322793619713,147443439837971715,473167132449112836,2473039149758874626,361136801954662144,290202912796639233,73468285256990979,595319580101460736,937035707981365249,217306387222431488,286985489285121,4827875645403031378,3746996024967692601,366537594299024001,73468274069012481,504404279304070400,286985487516801,4827860157801431574,288806339973480709,147447837884482819,853439825985209092,3965138001302062082,150307641942541322,73820111194227719,2244212083958952960,217334025306571524,4827859921581375489,298644955692269865,72982506655253318,451204392801219584,4342314471138721793,4827859912589770753,5915866609150329093,1103944866835071065,360927578968576,354330507036483,72539467893784387,83671735382655744,74383061151662848,91553034734224128,391588868232659712,4755802327593779201,286983292452865,73522143543236148,2666132130592194593,1955969617541398922,66819]

def w6_22 := unpackStates codebook 96 [321078920623879,11260386342939203,3746996011713889302,73517968817980711,2968998204684973056,288800550357568769,359828065158403,72906447113003015,2666132091869013248,92397459657261828,74383061150155520,867000102897664768,73496867712139265,853721300962132736,15710525829484315650,504404279302554123,284790809035492,4774660034321908773,595319580730261505,937035707981365249,361136801866516224,15782583423576768513,504404279302554123,286985486994396,73468284670565639,361136801866581760,16070813800751890433,504404279302554123,286985486994400,73468284670107655,361136801955514112,217318485242871809,217306387561054469,286985489285121,2090519144565901379,3660296556118277,73468284670219527,856254575752528640,1299007021898728450,1955969617541399562,290202994501289219,451204453467422979,1960191742481465345,792634647686152451,10746996090135125797,225220663315727361,72998793791930629,5779244226173088768,336464315416835,355430018647619,1019508150967024707,5915866338567389522,5908724537846923706,2473039211180065255,92115984684958464,89864184870880000,4126141687940203264,90145660083503105,4312284621456128,357629041933891,73471789333545283,360786272295404032,286979869900801,1599903772002386228,4126141749401747717,1]

def w6_23 := unpackStates codebook 96 [290365626257927,2378187799124868675,6351482853972784128,216605049097356059,73468813537968389,286985445582080,1103944863038249765,74383061151204096,226587360632386560,327942227960837,288704360155185475,217306473091368195,361137124249829377,361135143967391745,287165861134337,373855943693510452,284232433008641,6996060898332967235,1099734958862717214,3755439144528256512,73489317594398984,286985874185728,361136801955645214,217300932114186241,288806408692957445,147466529582155011,858224900589290244,13764970790460261378,2666132091867431427,858506375566000900,722546269595304962,230809485248300802,819936612560404741,379146798931051557,1955969617595924481,866101960787428611,73468285627531265,286985487324672,361172026410402114,5836666431523061761,286985490077195,2666132100440405270,1946705175431415043,361194126684783875,286986042933249,3108891122148261413,216632536888050947,361324823160291589,3746996011448664065,73524565887747380,90634946883630080,73359438153212160,74383061150155520,90427134820762368,124204132027745024,5908724484952752129,12475059705872397,6996167200130210898,3414011965541671198,109037573321649505]

def w6_24 := unpackStates codebook 96 [1008807437568051719,6989587756406116705,6989587742717580555,792634655457678859,819936611654763285,474574554563215668,1828742928068183042,73468284670570247,217306387222497024,286985489285121,74383061147709251,294422830019654656,860195354258244867,13981143572574045186,2666132091867431425,88175335006601988,74383061150155520,2161728942174901760,73468284670041863,860476700403188480,9585630336260441090,1585268189871473153,90634946997453572,109037573322268928,73468284669907719,352964757952000,7002922647084335426,290202906555515373,73468285256990979,73100218824872448,217322871293756160,6998031223168499973,17656096257514603172,504404279302554123,286985486994422,73468284669888263,12948969965753856,10475670018206007377,361136801957086977,217311863309271041,217311872234291461,217312434875007237,217301620147355909,217312452054876421,217312460644811013,217312469234745605,217312473529712901,290203643410383109,73468285256990979,904121814467756800,904966239397675780,905247714374386436,905810664327807748,906092139304518404,906373614281229060,906936564234650372,907499514188071684,907780989164782340,475435424937214724,1585356129293370116,1585268189871475866,1585268189871475867,2666132091867431675,74383061147779844,73468284847789568,73468284847920640,217301628431111680,286985489285121,217305945179423042,217312593788797189,217312598083764485,217312602378731781,217312606673699077,261]

def w6_25 := unpackStates codebook 96 [73468284747121159,291797286361580032,290091943826883843,290558832608515,286985487691030,286985487293974,217312623853568322,290203982712799493,73468285256990979,913973438652629760,914254913629127428,914536388605838084,915099338559259396,915662288512680708,916225238466102020,477124274797478660,73521044031603460,73468284849624576,73468284849690112,72906447124305408,4827859921578239232,217312675393175816,217312679688143109,217312688278077701,121318794822942981,361136952080139524,13841250509151993857,18236763745462453260,14201538479338488833,14345653667414344716,11607465093973083148,14417711261452272646,14850056825679840268,14561826449528128514,14705941637603984396,11679522688011011084,226305885654418438,217312756997554437,290202552488689925,73468285256990979,91553034727342848,73468284851066368,73468284851131904,72906447161267712,1585268189871482112,1585268189871475920,1585268189871475921,2666132091867431380,138310866209932036,4558487253319620961,226587360685654017,291839067803427845,504918923708269827,361136952080139012,2473039153572478977,90145659847918336,361173077067318016,217312782767358250,217312787062325509,290202384984965381,3746996016377757955,433194546302550275,5134948004515741697,446982267450097665,11751580283072151813,298644954669064198,3532857398370829571,284791563878659,75438815631705667,296996829604692736,73468405516075267,286985447089408,7364511295007491109,336464315416837,355430018647619]

def w6_26 := unpackStates codebook 96 [347458630255111,6990010350267598147,466545543283179,5908724808429866834,4827859911717355554,4827860206119551304,4827860171759812930,4827860176054780217,4827860197529616648,286999177084161,287334184517954,73522143543236148,2666132130592194593,361173077067105051,4827860081565499684,217304055393822721,217312791357292805,217312795652260101,217312799947227397,217312808537161989,217312812832129285,217312821422063877,217312825717031173,217304059688780037,11823637877110079749,90634946879882246,72906447161464320,1585268189871482112,6152198570310371166,288359809380419,296996829604676404,73749760233701635,4851890826206593792,283563454890248,4755849937207034179,3746996012841173066,1585268451813950726,1585268189871475935,2666132100442228389,352993810068079364,217339363967828999,217302942997283077,217301968039706885,290206091541741829,73468285256990979,73468284852311552,72906447161660928,1585268189871482112,1585268189871475938,1585268189871474342,5931803663545927514,73820111201190656,2244212083958952960,433194546118066948,5931803663583608833,181906502251463424,3414092455916797953,3746996012790860625,2666132362382869766,355142279431427,72906447161726475,1585268189871482112,1112464098538]

def w6_27 := unpackStates codebook 96 [73468284718678535,73468284852508160,72906447161857536,1585268189871482112,451204392012750599,72906438156288001,3746996002443699456,287260297731331,72906555074281794,230809485252834304,4755802483232604421,72906438189842433,284790722340096,451204392012755237,5908773292993675265,284792237394688,937103864765940532,217301633283936512,4827859921581375489,117415748577532929,217357115050754820,230809485302759425,72906748348530689,90634946879894528,217302818696880384,72906428089958401,284790740100352,3746996002417476645,194556383528682162,72906976232734979,216733756382331392,284794973061121,396655416806960180,72906044224831747,3746996002427581440,239592379802387843,284789252030465,325160772722443828,72904991957844227,3746996002431972352,72990203236647759,451204392017277952,284782088159233,10823275808823690548,216900882149737217,284789268807681,9238008739989258804,72931929120375554,451204392016163840,3746996004402233345,226644530873696708,288360235073537,216695273477112131,284797305094145,15939364985516448820,72970412027347713,264643652729848576,72906168778883331,3746996002430465024,4827896536123900715,3753750294832349446,399470166574039761,72903815136805123,1112458277888]

def w6_28 := unpackStates codebook 96 [285211665826311,9530461240799986484,284577067172099,73048541777460035,6864330261414888192,4827859911180484609,4827860377918243122,283275692081520,102812033795397699,95775159377871616,3261450559469929216,4827859912556216321,72519676684468947,11043670715581154048,4827860068680597761,4827860025730924822,283426015936875,72853928219325507,16159759892257325824,4827860107335303425,285354456252739,72790156544915011,266348995268068096,4827859912589770753,7013619018321887493,5908739555977679385,92397460215955538,90708609801339648,211179899832976128,4827859907405611009,72763768265835401,83671735382655744,9530461240784864000,4827860176054780162,290558832607877,73056238358851907,123922657053065984,13349513725359620097,4827860343558504706,327942227952368,294956879145027,284644868750482755,4827859912237449217,73170587568112102,181906502257820416,17384738991970123777,284486872858882,4831799802402514499,73666467312239346,15511241545918006016,283430310904066,205003943058407747,212603767429681664,0]

def w6_29 := unpackStates codebook 96 [412080478368498183,25141432940450304,5908725590113935954,2545097153110344351,5908737356949574144,5908726629495997886,5908724670990910911,257076814937194578,712835724759552,5908727724712668754,5908726908668871328,9894971594655138743,197967069324640258,268054337842008576,9378834229056000,5499458216607621714,831582985671168,741423024556370,205583401017737297,15375573404765886049,1684722710285345029,13862364273566735201,10980063793406435586,138592664925069571,129303692127046497,3414013022103130977,1828745042735571809,6990011451563907169,6993633930479993753,190383749188355555,6219756521962705249,1030007466173865554,25123901232257361,5908804131929198402,20902816935710208,1008837390621622798,446476487684939572,4755802329355386881,1122868920321]

def w6_30 := unpackStates codebook 96 [3746996470587785734,391025917272916387,2091416251585921025,3765853719506386945,379146798834581505,595319580730261505,4702602440405614593,90916422414434305,13038010129055757,5499458216607624274,7010804028036632832,7019529726547943691,90634946881139726,374951057276351488,294704348406017,396043229423411,2378238153875072564,246612864609829632,5270618944309297413,361162241032061187,231976062760910849,82194151269662721,233664959844795136,83883026899730433,117697269440004864,73749901531414787,3750091119500987136,101672063743295796,89003314489934592,4827860054758918912,4827860352148439338,819961897301321729,74366615700973876,2608428614633589504,879327832247042049,7580414693798325761,3750091120104964097,3750091466906009894,937087419319124409,2900893205853833984,12458613502001920,10088135780323836683,5427412725789053186,3414011965541667083,109037573321649505,362017508714155617,1588363298729558017,4827859921578230230,328]

def w6_31 := unpackStates codebook 96 [284790722265606,3746996002439110422,290558832608515,72906645268595010,284785994114304,226644530873710644,3746996003412377601,73749965771440939,86767960124637952,3909968905809576704,5134948004515741697,9530461241433325569,4827859935536611586,4827859952716480881,284486872858945,3660561971750467,5908773640832536402,33304207680471084,6990704142614331473,108756098347917579,4827859921631710817,591097456494641416,2666132131310207244,355142273336579,90916421974373387,86412822349810432,294703562296064,121621379212380196,90708609796997892,289021019501445632,17151118213359142147,12039810659223863554,3746996002417476611,1585268451813950723,1585268189871473900,1585268189871475952,1585268189871473633,3746996011009312425,289616954803684630,217429618393679107,2666132114398773509,480220499541755139,217339363967959840,217302951587217669,217300421851480325,4755802551952081157,73468478448074753,2666132100443612416,74383061147779844,3386797080474370816,4045639844641327397,361173235963856131,286986462363649,2666132100440370213,13043309627742421803,73497078097052930,15290846639211951104,73524565887747330,4827859907401561088,66441]

def w6_32 := unpackStates codebook 96 [326576480715271,406007553525827,353230995393603,82827310448963907,566699288290214656,5908771441812066816,22799594748379839,6992789519005195873,1036136194207080751,3170889279941912884,290490901615104,1598496676210540851,595319580122088539,287097141657601,74383061150139700,354042768343808,354042768328756,286985487709974,72904982562849046,90634946879894528,73468284718945792,216733550286870016,4755802327543447553,361136801069793281,13565686507003641857,3747061965600588034,2378255745524294661,1585311053678585088,1585268189871476111,1585268189871476112,1585268189871476113,298644954669075761,2019060913214128966,451204392801219584,4342314471138721793,5908724665408487425,6990126900351926273,1103945280943382869,360927578968576,72587846405408579,89864184870880000,90145659847000832,91553034727342848,90916421818401536,3746996012841173053,362033994671653260,366537594303021057,283553828175873,101058536072610115,223813288432780032,82196204263309573,2882658903792435968,73468284719011328,73468284863911424,0]

def w6_33 := unpackStates codebook 96 [73468284863971847,73468284748109312,73468284864042496,73468284864173568,73468284864304640,73468284748174848,73468284864435712,73468284701447680,73468284748240384,231192205439488512,73468285256990981,231976062757126912,75440804822253829,189241345074873088,73468284864566784,73468284748305920,12616271547876062208,2473039149758874630,73468284864632320,73468284681262592,981245958086476544,193678973249848068,82827310449099524,1585356130299757312,1585268189871476130,4827860123441693089,4827860077270532357,2679360308727775496,792723695142503683,4827859921578252054,74314904915411208,7971460039656192,74366569815242322,292069965250494582,289620253338567939,288988034152596739,2955772187887338755,3193615141614845953,1585356129322357248,230809485252625461,4827859926946677042,4827860158874911043,124502208661160197,536913862676992,5207005741575066194,4774660035433398273,11187785904674766849,4827860145990009090,4827859935536611648,284482577891653,73585039031206211,90634946880091136,3746996010988418048,136239609624462614,591097592847466497,2666132131578642792,4324340749153141531,321079743283201,397211460512323,3750091466906009923,292074363476246792,66819]

def w6_34 := unpackStates codebook 96 [73468284748562951,73468284865418752,73468284865549824,73468284865615360,73468284865680896,73468284865746432,286985491912192,866101960787429443,12904513876925808641,1828742928068183046,286985487757334,286985487106838,73468426370222147,361136851971869440,3891958912099155969,2973220183377903617,90916421911117825,792634655456428076,286985487160598,289623551873452099,288957247827019011,2955772187887338755,6998137523629326337,289046308313063727,290558832608515,12832456282883818277,12904501786655785997,14057423291262632973,226587360631129089,2189031241771974917,483316735615766113,13187689798120571652,988580800155157261,220037724399273219,361137850348994821,73468326464258049,286985650316544,2666132100441030693,16655718801278700993,74383061147779842,286985650644224,2666132100440454949,14493990980140862918,358076852323287821,220056416096945411,361147569859985669,73468326766247937,286985651496192,2666132100441035045,12836666317268518137,74383061147779842,286985651627264,2666132100441035557,15502797296671854036,358639802276709133,290558832608515,2666132100440369189,15718970078785637849,215931989084406541,216932703562433795,2666132114398773509,15863085266861493723,358921277253419789,220076207306245379,361139787379245317,73468327034683393,286985532613888,220080605352756531,361147664349266181,73468296365932545,359202752230142720,217441777446094083,2666132101245436165,595319580122087934,1]

def w6_35 := unpackStates codebook 96 [290279626375686,2666132100441039909,16655718801278701029,1002091599037268749,220089401445778691,246576358006718725,4755802327543447553,73468279538384897,286985503450368,2666132100441044517,18313043464151043576,360047177160262404,220106993631823107,361147767428481285,73468291081109505,4827859921585054976,361147771723448584,73468327537999873,286985654510848,2666132100441046821,9305844209410051712,1045438745450709774,220257626724828419,361148355839000837,73468296416264193,285074272494848,396638924132647732,220259825748083971,235880055488643333,4827859921581375489,290558832608391,284782084980773,354042761249588,4755802327540269349,72979013809012737,9738189773637628928,397201874086069006,220263124282967299,361134422965092613,286986814685185,2666132100441082149,3746996002412168165,2666132362382869763,90634946879882154,286985663816960,2666132100441083173,230809485252626117,361148407378608389,284890954530817,354042761249588,14209982728610858533,217205446870631171,284788580941825,226644530873710644,3746996003412377601,195347155710444331,3765853718197764097,379146798834581505,595319580730261505,11331901091894984705,4827860180349747458,323544181441265,5908773640833139011,5908725598703847391,6989675682595995692,14655003425801724190,3105025]

def w6_36 := unpackStates codebook 96 [1729383370481467911,72963608365305441,595319580122100736,1051912669919051777,216693010027578627,361148450328281349,73468286836473857,286985465111808,290558832625475,2666132100440376357,238731462197969743,5270618944309297413,287260297725443,20830535551092803,3414092457271372882,354042761250356,4827859921578158117,361148476098085128,73468330289463297,286985448137984,2666132100441088805,9882304961713475236,1055571844612293377,216734791469434115,4827860210414518533,361148506162856200,73468330406903809,286985533465856,2666132100441090341,595319580122088389,73468330440458241,286985665848576,2666132100440250917,10819053684206538412,74383061147779841,286985666110720,2666132100441092133,1058949544332821375,216900817725228291,4827860184644714757,361148557702463752,73468330625007617,286985666635008,2666132100441094437,13557242257647799995,1062045769076638478,216606148608984323,361136428714819845,14421933386157457409,74383061147779846,286985667093760,4827859921578197541,361135144519598344,1955969617595924481,4827875645402973443,3746996024967692601,220323597422494998,361148613537038597,73468330826334209,286985667355904,2666132100441096997,14205760603989151428,1064579043867034382,220332393515517187,86134882547269893,253964096289260288,4827859911700578305,284680146387267,73096920289066051,0]

def w6_37 := unpackStates codebook 96 [286986359538183,9660309418678625,359828065175619,90708609796966211,88175335010419456,74383061151662848,4990832816427778816,446982525030694913,1599903773025632517,9289796090331397,1065141993820915764,220334592538772739,361148660781678853,73468331010883585,6989587742723745024,351031974318617,290558832623683,2378187799128768835,286985668076800,2666132100441099813,14727052260857283012,4827860171761475841,74356832386154760,3746996011005981696,8936043260254945698,4827859911180484609,4827859926946677042,4827860158874911043,6989588073378068741,129585150158766538,11480238411366930785,9660309418672130,359828065175619,351031972151875,4630544847122667873,1828742928122707969,17171360853869891,354042761250356,11039448590970889268,73489381515658498,3761631593192305664,72792090152541189,2378255745530938112,955635450337055232,4554280516815355932,294704348404737,220341189610307907,361148682256515333,73468296617525249,73468331094769761,286985533728000,2666132100440575269,15430739702633926357,490370091377296142,66819]

def w6_38 := unpackStates codebook 96 [73468331193270791,286985533990144,5908723832147333157,73468331212210191,287157249582336,282393068936954676,2104306930322440193,7882421206778117,220353284236495186,361139890458460421,90919745307869185,1070490018377974528,220355483259700483,361138486004154629,73512255909855233,379146799048504320,4827859916901515265,287097961316616,1071334443760813364,216697408074089731,5908724817019797765,595319581116137506,73468331329650689,286985669321984,4827860157801616165,361148755270959365,73468331379982337,4827860114855568640,4827860188939682054,6989587743789547836,5908739556397613516,5207005741575045610,4774660035433398273,4126141688957829121,595319581116137473,90916422934528001,4755802327593779261,3746996011331223553,75444313191940357,286985669518592,4827859921578208293,2666132114398773576,5134948004511548358,16439546019219439617,1073304768145064718,220366478375978243,361136437304754437,595319581099360257,2666161770111172609,16727776395316629223,1074430668051907342,220370876422489347,361148798220632325,72491914739646465,186973051835007744,4846717628380807169,379146798935244801,467645054910465,5908724808429866834,5207005741575045610,5490540545]

def w6_39 := unpackStates codebook 96 [354056350728711,344434902384451,4827896536123916355,4990832959461261576,446982525030694913,1599903773025632517,72766801385095429,2378255745531003648,4831826191084179968,1729383632173793314,355142273337396,286985670173976,2666132100441108005,17304237147620050644,1076682467865592590,220379672515511555,361148832580370693,73468279555162113,595319580104082176,2672886383226650625,10026420149789331189,117697222212387589,287260297739267,74383061147699779,17736609095764751360,1078371317725856526,217208680981005571,4827860176054780165,1729383378769150216,3674938416971568677,361139916228264197,10098477743830401025,73521044031603461,6989587742722499840,73054039337751065,577925301808939776,23081068370526209,4831826190741954840,6989587756406931484,286985534579982,4827859921578268197,361139924818198853,73468274740101121,22799528965256192,2666874666116783713,73522143543231354,1036121900516966446,362217626602148193,287039127027713,15867307391512969780,364654354201904390,287039177359361,9598296710212673076,361276654481376527,9814469492380729345,364662050783298831,287039311577089,16299652955739971892,362226632527774982,1]

def w6_40 := unpackStates codebook 96 [73472545294385671,3746996011219760128,3747083950431209189,1121734956813717392,73468835264463109,1122016431790637824,73472554706141445,3746996011220022272,1123986756627402646,73482128188244229,3746996011220612096,1125394131510955933,73472559001108741,3746996011220874240,497704933446193057,73482158253015301,3746996011221070848,74383061147779794,195980251090993920,287039714230273,10895333402895951156,361851699062703364,1127645931328634881,73472567591043333,361581219202286080,287002233929729,16948171302081898548,3746996272951788806,394966566946801388,90634946934407169,3746996011221464064,1129053306208194474,73472584770912517,3746996011221857280,499393783306457008,73482222677524741,3746996011222053888,74383061147779973,3746996011222119424,1131868055975301044,73482244152361221,4755802327566857216,336474435485697,73851120841196867,499675258283180800,73471085827326213,2612932213192012800,186675084184911873,13561464383321669893,364718125876315407,336474485817345,360722500620977475,90634947504832513,3746996011222905856,73328917242512946,86767960124637952,73538636220875520,74383061150155520,13349513724780102400,284705916190978,72793455079787587,197387625974285056,4936892417]

def w6_41 := unpackStates codebook 96 [3660489007825415,5908729056152530514,189804294731595820,6992789629527150848,9466874697395275231,73482299987878145,3746996011223364608,73588337562158447,3746996010984682496,73538636217713059,4755802327533237248,3746996012790841345,399410483764486,341136367498307,326842716325187,294956879120451,323544181457219,5908804427158716739,7971460044947502,6998137524967197778,6996448877239558475,73482373002322282,3746996011052250112,383989042855084485,13057061224087486465,364753310248404226,287004767289345,16083480173626777140,362401454876591375,287040720863233,959829674962302004,595319580100084480,287004817620993,9598296710213263668,360724699644232967,286980557766657,3257228434875606068,89864293851332869,1145941804811043584,73482471785627909,3746996011225854976,1147912129647808493,73473250490843397,3746996011085149184,83671735379231465,103937933702611712,3746996011226051584,73538636219220870,188380426716070656,1149038029558644737,73482506145366277,3746996010990121984,203563582783557620,261]

def w6_42 := unpackStates codebook 96 [74312499163562503,3746996011226510336,325442247699271672,73482531915170053,3746996011226772480,1151571304345043381,73466773680161029,74383061151793920,18173150400690995968,364788494620493071,286983292452865,2973220183373682996,18317265588856225793,361051254597682447,1189570426204979201,73483128915624197,5908723832123372544,4827859935536611728,73508073213330315,352131485946368,361869291248748611,287043522658305,9958584680402946100,73489381515658512,344434903306752,420301204686915,12624715659806280500,362413549504496899,286979601465345,2104306930268802356,4827860158874911043,4312393605710085,4827860519903830610,4827860206119551304,4827860171759812930,344434902369203,290558832623683,91553034727033667,1192948126927897344,287432968765701,14282040322678624564,290558832608513,364952321856962883,287043723984897,379146798931349300,287043740762113,187536001789539380,379146798935244801,6990092815072034817,4827896536124838425,4827860206119551304,4827860171759812930,4827860176054780217,4827860197529616648,20830535551091174,8525877234920078674,0]

def w6_43 := unpackStates codebook 96 [3747076477221601798,1195199925735198869,73468079350219013,74383061151793920,1195481401433080576,73466730730488069,351031973925376,4827889939054135363,11471794659001379841,290558832608516,11039448590971869236,361388804667409680,5836668243829522433,3746996011237520384,1198859100432437408,73483266354577669,3746996011237979136,1199985000339280038,73473284850581765,5908723832223511552,340856661082127,326842716325187,12386286249773123,362419047062749010,10607103026797936641,360817058620966151,287044093083649,74383061147791412,115743390771004160,3746996024967692549,1201955325176254637,90924754881478917,112084215352607488,4827860064385630469,1202518276471531521,74196432789176581,73538636220875520,181062077323494144,883549956328325121,4827859912237449217,4827860064385630529,10471432402793139457,189241345080164355,1006405329637888,5836668013255859282,574597128968364288,10475670018424123233,4827859921589515265,5836715700026081544,3746996011239355392,937103864765940458,739224004219392,287005169942609,4379951668]

def w6_44 := unpackStates codebook 96 [73473326978433543,5908723832224166912,286987688083490,12386286249773123,73483399498593874,3746996011240010752,75508961054622600,7971460073210624,3905747124729586258,6989587743789547836,4312284636074521,5908724817019818578,5134948005639815202,4558487253235728385,4630544847122661377,4990832816490217473,4827859910895271937,3414092457271377153,1208711048081801825,73469273351127301,3747797950072439296,1210118099500863689,73483446743204101,3746996011240731648,1211806949361127632,73467830242115845,74383061150155520,190102463771132672,15290846639209632564,365025989132092688,287044848058369,549512821835381812,13205398537367650305,4827859935536611585,4827860352148439308,4827860064385630529,3660561971741113,5908731371139903058,6989675682595995692,129303715815055646,6996448682025496417,3747436210988056963,354042761249713,3747499982612143713,3754138417035020189,74383061147780018,108756195501753088,15362904233247564596,294956879119618]

def w6_45 := unpackStates codebook 96 [284588878594566,3747420817993042785,74383061147779819,3386797080474370816,73468182429621601,6989675682339046144,17092289390804099358,12949236203193602,10475670018206007377,3746996011242304513,92397459657111301,326303165308158720,4827859972803198977,354330507018722,1222800966127175747,4827859972970971137,76838558358376699,4835002327607755520,73161791475090411,14502435229423977216,300734734139651,1262770412820083523,4827859912640102401,76999087056028654,12052477032363148032,284340843970821,1266429587517191747,4827859975554662401,73052939823944086,12124534626148565760,289859876946181,88175335007426627,73165090010911232,11331901091984589568,286561342062865,266911945218694979,4827859975755988993,326842716328353,9660309418678625,407930908550078787,4827859975823097857,77025475335098789,12124534626402648832,283550569988369,1272622037004885059,4827859975940538369,72765967289090691,13061283348727743232,5908724086623699203,4827859916968624162,73167289033229258,13133340942679753472,283361591427345,17278275]

def w6_46 := unpackStates codebook 96 [73053773098123783,14718608011535532800,300975252308227,1103972763061782595,72883615035445760,9818691617021379328,301013907013892,553734946486201667,4827859933074751489,73055138847197105,14502435229453271808,4827860442342752529,406007553528266,1283036611144174915,4827859976544518145,77071654823461772,15078895981790642944,286565637030161,273948819636474435,4827859919535538177,73361902591345802,17456796585213051648,4827860197529616643,77100242125783736,13205398536976024320,301190000673031,556268221277269827,4827859977098166273,2738672646320361969,5908737356948656640,4827859977131720732,72480094265870265,17600911773016015616,6989587876933533969,17817084555404133145,301237245313297,119137582445623875,4827859977282715649,77121132846711481,9242230864891298560,301821360865554,101123183935087683,13565686506941268736,284705916190983,83953210356828227,77277263500038656,10251037181431530240,4827860347853472018,74236014335427747,8449597330302059264,4827859924434485249,1828742929359860236,10323094918267932498,301885785374994,1338768656532090435,1179325235201]

def w6_47 := unpackStates codebook 96 [77291290911572487,12628937784684069632,301941619949829,1342427831230177091,4827859980118065153,77309149335065254,12268649814495412992,283559159922962,410182708363636803,4827859980235505665,72793455079785147,12484822596609393408,302014634393874,284644868751535939,4827859980319391745,77319044939712449,13061283348913341184,283189792735506,204424500389000771,4827859980453609473,77330040055989682,13565686506995270400,302079058903314,197106150994525763,4827859908210917377,77337736637387457,14214204853521236736,302122008576274,1354249780252035395,4827859917035732993,397211460506316,1355094205182168387,4827859910895271937,77353129800176335,15150953576015151872,302173548183826,1357064530019144771,1828742929079009281,14214204996316041042,290023085703431,1357346004994995011,4827859980973703169,73663168777360088,15727414328319099648,302207907922194,212024324759336259,4827859981074366465,77370721986217928,17672969367157555968,302233677725955,1360723704715523651,4827859933510959105,72828639451878115,16447990268512912128,6989587885523468562,5908739556397613548,5908725499919598216,60134916130]

def w6_48 := unpackStates codebook 96 [1011944344242094599,302250858518610,1362131079599941187,4827859981258915841,77381717102498537,17456796585230549760,17024466410929127682,287759637938450,1008896476501358915,1364101404436917571,5908723822823145473,4827859981376359936,77389413683892976,1828742928013935360,10106937486368178258,302306692169988,104219408679292227,6996448722620010752,5908743558902514051,5908743568847016695,5908743577436951289,5908743586026885883,5908726616611099389,5908731306715386623,5908744165847470977,5908744178732372869,5908744187322304466,5908731315305321353,5908744200207209354,5908744204502172376,5908744217387078542,5908744225977013136,5908744230271977428,5908744234566943630,5908744243156882324,5908744256041784215,5908744268926686106,5908744273221650389,5908744277516616435,5908744281811584440,5908744290401522591,5908744303286424482,5908731332485187542,5908726625201034148,5908744316171326373,5908744324761260967,12200814347619008601,13425793463762419731,1417598144317882369,0]

def w6_49 := unpackStates codebook 96 [1417790578728632839,1418161092649636352,1418724042619113984,137168473941955072,565573388209181184,1420131417789256192,2545112549198680576,1420975842485096960,205285418306458112,182204470017020416,5555084931846656,5557283954203986,1422946276227419474,1423509117510636032,1424072067464188416,137449948919910912,256795338809954816,128442749429961216,5908804427163259392,5908744475085112271,5908726633790965725,14939003087115785165,15155175781154553875,16812500444077228051,15299290895008006145,15443406157390151699,5915866238932877331,5908744530919691223,5908744543804593114,5908731366844928989,5908727724712661985,5908744586754266083,5908744595344200678,5908729043267617182,5908744603934135272,5908725598703846851,5908744612524069866,5908726908668871146,5908744621114004460,5908729056152523759,5908744638293869495,15155175959423882227,17893364355250126851,10543489763415031827,9894971417107234819,16163982098440519682,85871165447]

def w6_50 := unpackStates codebook 96 [12386020012327431,16308097234507012449,9246453070832992263,9606741043237224468,9750856231363411988,14290484579382984724,14362542249841131525,13786081497554485253,10183201795691642882,10255259326311694356,10327316920366399508,10471432171910463508,10543489692984279060,10687604954074578964,13281678339473539092,10903777736238694403,11047892924348104724,11119950441227616276,11192008057847676948,1485152137637920788,417236075784589824,5804674072596992,5806873093983058,1486841095940742226,1487966887192384000,2224664215310848,5817868210115666,2225763722046034,5820067233516626,5908729090512287314,5908745462927594672,5908745471517529266,5908731409794597620,5908745480107463860,5908745492992362474,5908725504214566350,10399374514504990819,15083118126987083777,13353735852779503621,13569908661283848212,15227233301020409876,13641966238292901893,13714023840333561876,17244845934468268052,14002254280557461511,6995430942597775380,89210819780]

def w6_51 := unpackStates codebook 96 [14267404740546789895,6995436440499216660,258219295566271689,14799132718550797153,6991822345563300116,1499805417920858098,15159400957660680545,6995450734151229716,258500770761086166,15735881496878438497,6995458430733082900,183628427090269406,16240268145289650273,6995466127314936084,258782245989455077,16816745471871870817,6990010350618435860,129022292380246358,17393186377131421281,6991826743524614420,198265126231545075,17825551848532407649,17969667045198815508,6995492515595575572,259063656306770411,6990704143369327969,138592361124005338,17825535239893876577,9394813943094665479,6991236306093433109,1551033808535491973,9827159533091675489,6995649745767719189,129585149621900683,10187447524756018017,1652982950027541]

def w6_52 := unpackStates codebook 96 [13907116770357150215,6991831141884846338,6991832241829647760,1554411566657505275,18185840497326920545,6990329208773632263,1555818941624948117,11052117079591589985,6995668437466505493,6995671736001519897,6995673935071221151,1559196641546802593,576004911873238113,9394814097713127521,6995680531830628609,612596294969529767,11052138777765339745,6990895457270587651,109037561684493046,1036133219378430561,12637405868075625825,6995692626723758357,206427903743821283,13069751458072998753,6990330308515488021,112978211576550839,11124196444818749793,6995704721130610947,15731651856911439293,10111195805853554690,9318262104778738434,3393271478011449601,5909226635569207393,206129904663331547,5915584810469839371,138592664919709726,6497]

def w6_53 := unpackStates codebook 96 [138205334601990662,5427494307550697554,5915584965074768398,129567658730504459,1730157765030302546,6996448782482747218,213464710247417312,255934481646620257,4827889599084957184,3315479744789349262,6431703273732784896,124484507501347328,7971460046013184,4827860627010486354,4759742208367526558,12950731975819751,5908739617226358866,4831888570791890445,5908737070310752291,3193615110510870574,7971459398324736,2189031241771503954,1036136194957708129,20919308289838403,713935233910866,1752478599539073618,256778846071177742,20902816935710208,2040693770173301518,2473039156271268608,275074719557501440,4827889597759557120,9573040845234732,4831799593074032722,5908729086217296930,5836671526539101648,7002922647086326016,7955071066071320,10394886387543920910,3678877953279852545,83677456258630327,75508961054835456,0]

def w6_54 := unpackStates codebook 96 [353252520755719,82827310449280323,959829681824154368,5908771441812066816,22799594748381153,6992789629527317345,1036136194296668463,549794296814454580,883549956328325121,2757047402270752769,10399374545407639553,12475059705872387,5836696255585575506,819940560157434112,6996448708030181217,16299371480754893582,326839293706497,72883615033264195,90427134820762368,2757047401306276608,3337730329690701825,5836696255587963392,819970009164964096,6996448708046958433,5836695907756160014,12196592220836410368,4827859935536611589,4827859952716480804,287742458069313,3660561971750467,2040693771506560594,6992789629527150848,423445122308989231,73160627963629153,73161727055822861,73162822272483374,819936611516625664,211163407154656051,3688166625258766600,72791187337053166,4827859934441255936,51678422248449]

def w6_55 := unpackStates codebook 96 [88105554706432519,355142273090304,4827859934454625327,326800642080769,420301204686915,353230995393603,82827310449145155,3749334902457088,14362542351992237650,6989675682595995653,6996448877239558430,73165021291430414,285547462942976,4827860175621983841,4827860197529616648,72768166312346086,5355342918154535680,5908771441813049856,23080960779223158,9394842392594547420,577195449457139969,9454181706757242881,9526239459690807554,290558832623618,3747419718860931395,267176927520360356,819936612560404744,408775333480251444,883549956898750465,13133340943732375553,4827860064385630469,3193615284703333633,5908753849625235968,6998137524967179724,4759848613514797323,6989587738105413666,819936611516691230,181608534600053043,3688166625258766600,11904152226286862775,73053970616092679,285646246535424,17224073949500132403,289902826619138,554016421462912835,1132550356993]

def w6_56 := unpackStates codebook 96 [420047852143111,73056238358851907,4990832816480731904,4827859911734132737,321345158185400,101123183935142211,3045277777376854784,883549957938937857,4827859911281147905,74240412381938675,12845110566533350144,283563454890245,101686133888644163,4702602440242250496,4827859912690434049,74249208474961864,14574492823462429440,284486872858887,82827310449281859,72886913802981888,15511241545918006016,283430310904066,10160475901620685891,15587521293876068355,17533076314579402754,7084725179096629250,188959869370257920,27111757849383424,959829736383587154,20919308289856000,1004206303727442,5908725495624640594,15083118113296875566,4418594200364384259,12475058971300352,1006405326913362,740323513055314,2040693728556884306,119998500164817408,33304207338000896,2226863233758290,2232360791820626,2233460303503954,572345295671722065,10115370182458399329,15807941872486670594,6991826743524614402,1011967819055808]

def w6_57 := unpackStates codebook 96 [5404320686766555655,819938721909700705,13934422928461515617,17104955760463274242,576004559686164737,9322736660926005857,6991981774641520904,6990330308199276814,613440642355364241,4294752955668817,4827896467639242051,284701353705500,22799670699132980,107579516213496627,8525877233568527360,3747419718860952064,333605022745035660,285654835528005,90634946997422388,11687966937304412928,73168319825396996,4827859911734277120,294956879120311,323544181457219,3749334700196163,2040693771506560594,6989675682218201600,3414022504272953996,3678984623492241505,4395808128768213688,4755802469269517312,3386708027451375617,4698380500249773620,128353852972875009,468744144769536,72886849378467139,4395797834603955154,3747043551954620928,86412833184612807,772270603634644,17184554997326659,501660770287186,2901214679873374787,13205398795149574205,4414423738175470851,24802099244]

def w6_58 := unpackStates codebook 96 [416931515063337479,5908753849625170432,6998137524967178666,4759848613514797323,257340826957382610,3386709708342059264,6990362195246722115,4756226034647654703,3386709940268696254,2396759442059338051,1007274034201002,468675421508674,2666555808292042307,9522043375440954243,203265615585150211,361580050971167749,286992267214849,590815980545211173,73496869877383169,4755802327596606720,286999145938945,3746996272951790659,73587169331055624,3674938417800553728,73466670332510469,286998332122368,73524811321573698,2091399758907519744,7724799266249507077,3761631594163470597,3905746782239326469,374924674380857605,4827859935536611625,4827860180349747468,5908737010180292902,12475059705872458,22799800906816594,3414022505027935841,2968732390926653537,4755802357692104705,4698098840777195521,86412822786015233,13020417941962765,5494954616711818306,5857864930975301888,104441270539]

def w6_59 := unpackStates codebook 96 [5866501468999385606,2666132100419494926,2017967775335056724,290490515739136,2666132100759388709,13052839099383547785,354042763412737,4827859951676400677,375490372628381697,11035226466323464193,355142273336578,287067050943768,371306279290864948,73496949870297089,3905746781219337216,344169486745861,290558832617795,294956879150659,90427134820137795,1081219052843975424,5908773640833159680,419206400750780460,6992789629527150848,4294754176622895,290490113145139,9585099426679062067,4827860343558504706,5908759000412848488,867000163411040256,14277844581948260353,90916421804164353,72588680503820321,867000103427195648,75444096732561409,9289795345458432,4827859908156536357,294704348406017,16371710687151981861,3746996272951797249,355142273335964,4827859951634691096,394759906532353,294956879145027,2018096637223698755,4755802469255361536,1756685335677566977,101388166237555507,73362933388738588,879327831634293504,287733599707393,82810818311307572,14354113306057441313,3674968434449383681,27971863573943041,2171715]

def w6_60 := unpackStates codebook 96 [9302972261728775,4827895257347679058,4827895347541975342,9291565868523820,5908753640295235666,5908729099102192042,6998137524967179255,5840712524083716363,9643816584364558,5843527276517147416,4827967935896637977,1639655707509193,1729419859583836467,1015634344271682612,884715434237773860,294704166273025,2666132130588951589,123906164374925576,3746996432721150220,101387066726417136,4827859911277556736,284486872858945,3660561971750467,2040693771506560594,741423032193536,3414022504272953425,109037475097286753,3674973584753954401,2672886500227555585,12259153328515907878,3674973841830182913,216989813742610977,216931539810779397,217202019489677573,1513210857776032005,12904501786655785727,90916422863356674,866101810431396608,73468279537336321,286986366359040,13697135321190564645,6347260729204349702,354042761249563,2669227208496137750,337597314434307,792634655458792971,286986040619286,110643855120204580,361171977555477291,73468276030963713,488383321098813486,251944293428953883,1585268451813959173,4827859951676490390,3891956195565174785,261]

def w6_61 := unpackStates codebook 96 [286985445573126,792634655454243606,286985872966166,9229576580987421477,1951759583156699906,226628038199411512,73468534365094149,2666132100442957056,368507919136003587,3746996011834540033,88107388606940470,74383061150155520,196824676017390336,13061283349694447617,4827860064385630469,3337730331045269249,12475059025433088,6998137524967185490,4759848613514797323,590815981370277903,1585268190192336897,374936763627209528,4827860081565499684,5908766696994242921,1588363298010827520,4827859906495579001,4827860081565499684,361134336814098433,321345158185372,3746996146183283990,116041357700726789,1828742928592470017,11260386342939203,2596382359802887988,7882553564659713,11260120105668886,321078920600598,72522708981767446,233648419945202432,82264360495455237,3045277777355293440,3104669164938395649,374924673978305283,321345158185344,83953210355722051,11260386345112064,3028727924030849076,1729383536896835585,327675990352406,1513211076903396886,16727494920340170499,2595617258604659974,10026420150312566785,83935618172323073,3750091119098209536,3678033872868475148,286998926131201,372995073316565771,16502598166831431972,83885208742396161,0]

def w6_62 := unpackStates codebook 96 [321079356883463,72591144940284483,127830322028036864,2882658903789768453,283244590540032,327942227960899,2882658903789768515,11260120080983296,2882641312258008628,3750091119099323648,12949171781632268,2595540292975215115,4827859907153952769,283189792735530,75501423372534083,2669227401735834368,2605671034034339589,90916422481543169,3746996170949656616,327942227960840,3028591807910379843,321064780693505,9238008740543183156,3674938678913869313,75475099515421084,4702602440295269120,4827859924535148545,5908737010180292902,7971460044947502,3414022504272953425,6990420468513708385,283292605174030,23081145675725108,4827860080490722315,294850378006529,90427134820331587,2757047401271673600,3337730329690701825,5908760446695657984,22799498150543388,1756737423500451425,101388166795234913,1036109395533171456,7584906201764596788,2905385130535354369,6996060898333708800,72591076247036171,3750091119054894080,354042763411855,12094644868660]

def w6_63 := unpackStates codebook 96 [12949399495967239,82810818428748084,13345306989643890728,72558095169487105,2204525964296681,2892229053008207939,116620800983646976,257060368265396992,3325982039342186536,17260133629448704,5908729073332399186,285787261789929505,6992789629527150848,137713893137473839,792636318681686272,4756227134299582019,792636421759304094,2036471467423736131,4827861597672178315,82260117235434146,586593856468820992,3746996170728145188,3750091466906403084,11260317626007846,2882627177034034755,1513276716823609405,320005128389894,12949000114476555,2389160865661911122,582371869219431424,435442072442241292,6989587742716068524,73468284681127691,361136805967764992,217301963493084417,288984671193213189,143277360232602883,202105630365123332,121323411560792836,226587360631142404,937035918366278941,216691768812635904,73514460450390277,216692868324329216,73507863380623621,361134422415312640,73468275394412545,3746996011713897728,73517968817980711,6775384314743174144,294422829990085639,3459649620698006355,217302942745624837,289071532611798317,529743602767966211,5693700018175954692,5981913931701093635,2666132362382869763,354042761249615,23081003941841189,2666132272241255710,3243476838586450731,5402263813]

def w6_64 := unpackStates codebook 96 [287140089169671,3660399635333442,334475747524690,354042761261108,83655243274978612,3674975783777206285,512847464525472513,287140089168865,3660295734327047,3660295734304775,3674951594568647446,15709683423222172929,361173077067105025,132860797624787713,361223813498733827,73468275411189761,3746996011713897728,73517968817980711,16359044321787589632,504441645551518723,504404279738696796,286985450751029,15718970078785654565,3243476838584222465,287140910989573,73522143543242804,368454061521305635,504417456298917889,286986040629252,239559394453685028,287191578248500,286986141292822,194804873156690724,2161817981309486339,3674938417826975510,73468581358076165,133443457071054861,354042763412739,287097139336726,355142275237172,73496867685537310,90916422460716032,73514460770598925,3473401216990917632,72763502850212101,250255444138869504,373011518763368845,3746996011616436225,216669855861113093,373011518763368926,1585268190629593089,3746996010984735525,373011518763368926,351032397856769,73508073213331523,374924673360606208,2017899799491126017,2522302776861398528,73517758478751232,73514459860768256,1585281366866339072,286980571333085,233648419942770484,373011518763368926,286980574543873,373855943693510452,1585305556123648001,3746996010984735531,360814859597710637,5908723832754274305,34]

def w6_65 := unpackStates codebook 96 [352011277763591,73517968817981507,2820660891958457344,216965624889344261,11890459685863621927,499058522437256449,73472588797444357,2666145277438862592,12980781505346733953,368507919136009473,4755815504536666125,73514479226519565,287165934544128,4755802469307616549,73522151548059649,2102377282999235328,287196745564421,4541092973894776372,12196592220836659201,4827859935536611589,4827859952716480804,353230995391919,3660561971750467,2040693771506560594,6992789629527150848,424008072262410543,350963677335137,2812366184811399219,375489676842107141,15214566920523284481,2161817981309486338,2666145277433455653,374924673360003481,73497022885134337,3905746781219337216,326577300701445,290558832623683,83953210355985475,409901233387356928,2757047402270752769,3337730329690701825,5908760446695657984,22799498083434524,1756737423500451425,90128068215180897,366521101624816384,73466777708658689,73517870655365376,4827859910824113152,959829822282949121,11844781897307673088,74366628586668802,13]

def w6_66 := unpackStates codebook 96 [2161728955495941127,286980604806693,73522143543242804,73467035675590691,595319580125049856,374924857978322945,373801879248839425,2666145277436755969,4827859921554571674,73473284598923528,73517753535103011,10602880953567753216,135430145745170439,82759364049438006,375540554404020736,4827860076233752577,290558832607900,75508961054797123,14070089665178125056,4827860180349747463,5908737010180292902,7971460044947502,13934431233810432081,1756694114489819394,86412822282702433,74314898307612716,290490113147392,370702694668908069,72539403470045506,3660284983246861,3749335237994804,2522306285970394435,879327883102860288,9853003741799169,9925292051211828,5908761198361457678,205196369734139917,711388347970560,564992846157185331,2161817981684826880,5908767043763381059,4418594209138868270,1625430376075776,14939003035576181074,819970009124110341,15655091064876904289,711668285898754,955640531537565793,6998137535425746688,189506342063506083,714803941212810]

def w6_67 := unpackStates codebook 27 [714686937105414,9907828127025475,3716478151897870,2666145278459121182,937087372292589609,8144800809898606636,9852887777676545,2161742402554102067,82190955779794469,287140390911267,1593711322516034840,18885211936851229,2387753490242213918,2668101446561506304,3100446873367162115,217861636973995779,371288584044676397,2522339069589979434,44130808102952]

def w7_0 := unpackStates codebook 96 [73468284670039047,288797539586437376,15422322322563990787,8142509247322915331,361136801785317167,145196038262685697,512971652397859588,73468284670902925,73468284671230065,361136802048050944,361136802125345025,288812028775563265,288817517256836355,1225522287453734147,1585391318027404290,10306206276639720450,8142795111772852482,286985486996992,6990997312312119558,151457728353562881,94857552499901188,361136802093203553,27304194834723073,8142795111772852246,1585373725841371904,31807793405362709,1585373725841359908,31807793405362697,8142795111772862998,73468284673136128,361136802680406129,217300958722420993,192812652566741253,4261813107724452612,514818217752199940,94857552499901188,73468285460742241,73468285527851121,361135586350006385,73468508846977281,8142795112329773169,31807793409176576,3747119139165252404,4827983049734193923,374998338153547037,8142795331873042689,31807784463188736,74399555700992338,5908846960425697393,323608613290305]

def w7_1 := unpackStates codebook 96 [82759153663217928,31810578121052416,31857666522418529,31837875313126497,3418526172620849249,819970009361094769,595053910949965665,151436690110570753,371634947293956,576461873340482070,2017899618548974552,151436569851486464,371634947293956,576461873340482070,3170821123155821529,288797290494189824,576567405703136515,937035707980055514,149465046718636288,1585373721479414532,11891754820450845698,286985486996226,73468284671230049,217300962691254272,288817516988334341,1369839789964068099,27303077119984642,576461873340482070,73468284671034052,361136802125340928,217300993032323073,371636557578501,361136802093269073,287260304015361,361136802026160209,73468490801020929,217300971624091904,217339365578244357,146673752992645381,1657431315517342468,6989587742716068410,73468284673136384,217301117652984064,149207028051476741,1657431315517342468,286985487055618,73468285628579937,361136823868612864,5836666568777465857,286985490081280,73468285527916641,216931462954377472,231993656553242885,1627390213]

def w7_2 := unpackStates codebook 96 [73468426437399304,73468534633554176,73468453029175552,361277544428757248,73497146822819841,287197014024448,6989587743575900257,27303077724111872,10111426004988790867,75526554850951427,6989588001756045568,5980886957795201792,3198118884599139585,10768388600633254400,8155861744147656963,3337730331046211864,5836696255587963392,819970009178923264,595335385926676321,144660580208279553,95138547061031684,361136801818675200,16071095275942314305,294690641674754,288822407462912338,1585268520533427459,90634946879882242,217300992762775552,150307643234189573,113161736747811588,5908723845065540610,90634946934407169,361136801816840192,16143152869980242217,286985486998018,361136802125316434,217300967379959809,379146799299952901,148644076491767809,371634947293956,354042761249588,286985486996759,73468285256991058,288803320494113280,1657326114571355395,5908723832147149370,361136802613362689,159621600584531969,371634947293956,286985486995991,289070412011143506,1451699012867]

def w7_3 := unpackStates codebook 96 [73468285626227208,217306541810864640,3541518162644173061,371634947293956,5908723832147162406,361135363011772417,231993654948003841,2681049158839697669,3819053935709193475,371634947294014,95138546507262773,5908723834160362752,5908723832587550721,5908723832973426689,5908723833006981121,5980781580841648129,5980781457591763208,5980781569260912961,7061658930275126785,7989052232040494,8151076635810005089,4831923800007209227,4827859935536611625,4827860180349747468,1000561000317222,3193615284703333714,10835942526324331008,7002922647086326019,288797565373014296,73538636217660931,3747843721599518720,576461874413961477,73496867710829532,125546635723096832,4827859921578230292,361136802125316357,217300968084602881,379146799299952901,288817515382046721,576462135282959619,73468284671099308,288817515378066176,1441899583025251587,379146798008304642,73468284671229953,217300966987859968,1585268190944952581,1443403684951294978,4827859921578230288,286986292166917,288816514633631027,287260297725187,374643198380934181,361136801908719617,4185814383047409665,379146798008304642,1]

def w7_4 := unpackStates codebook 96 [73468284673135624,159621600579502848,73538636217647876,73468284670973696,12538609601337443072,379146798008304642,73468285628579841,290242482447663872,4827860252240184579,3541518162375737605,73538636217647876,286985490343424,143556799377769795,287260297725187,379146798008318005,286986043981825,361200792474027331,3113394721779810305,287260297725187,3766135192769332021,287205603934469,74400653336184132,90444727006810880,15564813046653539072,13055601292738562,7061648306169982050,8143311255111794716,8149387974300889374,368507919136211726,3746996011834540033,83603788979569974,75508961054835456,82827310453048064,959829682797232896,5908771441812066816,22799594748380088,6992789629527317089,74365530703159599,228280612781557760,286986292166917,361200582054361608,576461873343627265,73468426437394934,11459409256223290368,286986359538179,130331710327161652,3746996011009311248,217300975533229315,288811416641601797,73468490794730755,286985486996992,361136802024890376,1585268189874618369,12252042790640485378,286985486995458,288817515378049844,1153703291734000899,230809485281788930,361136802125316357,217300971507154945,261]

def w7_5 := unpackStates codebook 96 [286985454686215,226305885654418469,217300920084463877,286986292166917,286985487006231,158495700672643892,361189569741521668,361136802680471553,1657325783912546305,3746996011009311250,121318012769862915,361189569741521668,73468285628579841,515099211759563776,371634947293956,354042761249588,3746996011009323302,217357119345722627,286986292166917,3819053605050647590,233682504803222309,73468453029150981,286984648209664,374999435786394948,4899917516475990017,290627552094469,295025598612819,323612900933971,3766926886240595,2045197371402366562,2193537295720669440,1040639863305603953,357629041903683,2676545557920692261,361200723754550531,286986143596545,3746996011006034725,73522366864491805,374924673360999424,4827859935536611625,4827859952716480837,4827860064385630529,5908737356948763393,7971460044947502,6998137534553325649,3678984702945878283,576462149023432968,73468285525558177,576461873340491008,73468285458449314,576461873340491008,286985487319649,73468285256991058,145138867761136128,298644954669057083,1513992361435268355,298644954669057026,217300975533229315,150029096183660805,217339363967959812,261]

def w7_6 := unpackStates codebook 96 [73468284669963015,217300971284924416,73468285256990981,286985486996992,361136802108727560,286985489285121,576461873340482070,73468284671165176,1585268189871482112,1515461278989222914,2666132100440392201,160466025509618436,217339363967959812,217301100473090309,73468285256990981,73468284673398528,1657325783909410048,2666132100440392210,4251986286975714052,290242482447647492,2738190025140274435,3829748537504236593,7783387837462020868,361194195404260611,286986043981825,3113394721775631925,253612480184517891,287098229752069,375562385739822148,5980781580841648129,5980781457591763208,5980781569260912961,7061658930275127041,7989052232040494,10912503788707443810,8155861744147656963,1585268203830800664,510595612132181051,354042761249540,1585268189871485206,294422830018397237,231976062756914028,73468426990911749,2666132100444202240,9584545113921880875,73497078097052931,3905746781219337216,326577300701445,294956879120451,323544181457219,3749334710419779,2040693771506560594,6989675682170425856,3414022504272954263,290490354309217,361136802058336264,73468284671229953,217301117331900416,361136802125316357,288849416835039233,217300975533229315,160444744063779077,288817515378049796,649329820282455299,150307641942541314,17105668]

def w7_7 := unpackStates codebook 96 [361136801907322120,361136802730803201,361137046604414977,286985489285121,361136801907311624,361136802613362689,361137003654742017,286985489285121,73468284670403592,73468284673398528,73468284753811200,361136952080159232,288803228924510209,288813216098747651,303150847724946691,361136952080139523,217301130303504385,217301100473090309,217301117652959493,217300958739169541,73468285256990981,73468285626226432,286985487328768,286986292166994,361137004257214786,73468285527916545,286986359547392,4482489008496256309,361179901753099523,287333365907457,374999435786394948,4899917516475990017,83689327565059589,75526553240883968,82844902639096576,3766928481014528,2045197371402366562,8151076721081213184,4831923800007209227,73468508595290376,1585268219969742080,226587360631142404,937035918366278941,217301130181412864,217301100473090309,226591763274400005,286986292166917,361136802729399048,361136802059714561,361179691334696961,576461873343627265,73468284673590009,73468284673398528,73468533811582720,4181592258392568832,1657325783909401139,1657325783909401143,1657325783909401106,2738189694478334722,95138546507252743,286985490081280,2738189694478333222,3819053605047107332,226645630385455928,73468534633529605,3819053605049808128,374999435786394883,4899917516475990017,326911435819013,295025598597203,323612900933971,43909459]

def w7_8 := unpackStates codebook 96 [937035707980069384,7061693015138394624,8143312354623422492,8149387974300889374,74383061152187150,374924673359361024,368454060598100236,217300889550454785,576462204002438149,73468284673130900,73468284670973696,82759153663219456,3675749869387076096,3969641600929432578,150589116919251970,379146798011515652,217301118123245569,217300958739169541,217363562182476037,361136823868588293,302064431474540545,217357119345722627,216900676628775173,73468508863725829,3819053605049414912,228334480245719870,360749778847400197,4899917516056559617,73524634607224116,2977723784024638464,888053555956744193,2761551001899171841,3342233929319120897,6989617828914291200,824473677511815424,959845549487501169,74383061151793920,3660295734302208,73468284669918216,144953050302316590,27303193017123588,361136802679083272,361136802059714561,375490934681829377,3965419476282966017,1657325783909401106,2738189694478334722,95138546507252743,286985490081280,2738189694478333222,3819053605047216900,226645630385455928,73468534633529605,3819053605049808128,2108810529895258371,287197013999877,2955843497246406212,888053555956744193,2761551001899171841,7061647097662210049,12492651892965389,7266]

def w7_9 := unpackStates codebook 96 [286985487005447,8145728726588644465,83671797389095215,217322871293756160,144572619272825093,95138546557715204,208300278876226304,6989635004569682946,361136801803143168,1299288498167087425,2738189694478334722,95138546507252743,286985490081280,2738189694478333222,4050143444268686084,361173304683332867,286986463412225,231090960258509621,73497146816529686,3910250380846711808,344169755181317,290627552094547,353299714870355,4223580644648531,3198118884599139682,2193534910119830016,1040639863305603953,88175335246536289,366537594299237120,286985875161089,512847411945866262,8142509247322915338,6989587742716073227,361136801786758923,144609998783184897,517756727001940740,286985486991750,217301624107241073,217301959449772293,217301963744739589,217301628737290501,217300533520630021,304839410208211205,217352721299211523,361173094867403013,1657325783912546305,286985490727381,2738189694478333222,230809485281798916,304839083790696709,217306541810844931,298926430937415941,361189569741521726,361136824222416897,302064431474540545,217357119345722627,216933661977608453,73468508863725829,3819053605049414912,228334480245719870,73496868532781317,3910250380846711808,359562917970181]

def w7_10 := unpackStates codebook 96 [83603578597081608,75526553240883968,82844902639096576,256812931117830912,7061693015138394624,10984594436819845148,8149387974300889347,74383061152121614,226587360748712960,290304153866013701,2738190025140274435,298926429645767729,73538636217660419,73468284759578368,217357119345742336,375490935284302085,510877087113084929,95138546507252785,286985490343424,361212677286003026,231993654948003841,2681049158839697669,3819053935709193475,371634947294014,95138546507262773,5908723832197428480,5908723832587550721,5908723832973426689,5908723833006981121,5980781580841648129,5980781457591763208,5980781569260912961,3342234192934079745,6989617828914291200,8145728919863980288,83671797389095215,75508961054835456,82827310453048064,20919308448252672,2040693771506560594,7010804028036632832,3751042296983806219,2666132362382869766,355142276809987,296981436441899787,371634947491075,1382979536963]

def w7_11 := unpackStates codebook 96 [73496867718496776,297262864191013632,371634949653763,90634947483992869,361137003650553600,73468285527916545,323277944006144,217357166976172370,216619201652064517,73468508863725829,3819053605049414912,228334480245719870,73496868532781317,3910250380846711808,326577569136901,395081156724819,72592313171381331,82844902639096576,13055601286402816,27303194644196450,8145728604105416305,13038070909137199,101055237535631427,1657375244786279680,6989600919709221980,73468284681262848,288688971291099164,1657431316238501123,286985461695541,2681049157548062773,361200792474027267,286986144645121,3766135192769332021,287205603934469,74400653336184132,75526553247175424,4707106039869625088,95420022042853377,3342233884340387853,6989617828914291200,8155861744147656960,74383110003650840,226587362292216832,217383439089795333,271084722573017349,1592146713106514692,8142509247322915476,73468284684867119,216989736803135744,361135359267963141,73468279051845633,286985453184256,12188429445903903781,230809485281802243,361194269056172293,361189569746567169,21102593]

def w7_12 := unpackStates codebook 96 [73468279066460679,2666132100444923136,14206042078965858815,230809485281802243,361134139497251077,73468278565306369,286985481299200,286986359505446,180184667042153268,361162240847578371,73468427312168961,3819053605051053312,2090572926163419947,287197013999877,2955843497246406212,888053555956744193,5980781415889043457,284710479593793,3660630691227219,7061647103579139682,8142614779389935660,3418515565437481246,290559074834545,3819053605049432358,361190669253149483,14133984486219579686,4482489008496256257,374928195146810627,2676827032901582849,228334480245719870,73514460718825733,3766135192769348608,287205603934469,83689327569077572,82281952681939712,90444727006810880,937121456954168064,7061693015138394624,824473677472006172,1040639862936514417,89864185324902753,73522143543444224,73468275428032540,216696312863719437,15935424748111921413,3113394721775631873,375491145100231939,4478266883849781249,15205055041066304299,73497146816529666,3910250380846711808,326577569136901,72824310124841043,90444727006810880,937121456954168064,3039744]

def w7_13 := unpackStates codebook 96 [15060324140387140104,7989052232040451,15235971594841030753,4831923800007209219,290293416984840,217206486254485827,2738190025140283653,5908724089878676422,73468283246215169,2811138034624430124,287098229752069,375562385739822148,5980781580841648129,5980781440411894080,5980781457591763242,5980781569260912961,3198118884599139585,6989617828913635840,8155861744147656960,9660413869191448,290558832623683,202984243217892660,11683778278962824451,2669351448978195201,3418513596529968046,1040612993278371365,3746996011017634597,203282107806843780,287501688242437,73468839559430466,5908723862248502528,90634947001516033,90634946880091136,12985285104977064960,73538636217654529,16804337588984689664,73538636217654530,3746996011006112768,187238034134335908,368452502045065477,2824882870651387905,287067896545541,3910250380846701877,326577569136901,406076273002579,72793523799264339,82844902639096576,13055601286402816,14511161071244422242,824473677472006145]

def w7_14 := unpackStates codebook 96 [287097139495432,1040616946461602095,3747494295884597315,287205603934469,371634949457220,3910250380846445621,326577569136901,74400653333666899,204442092574626560,2761551001899171841,3342233929319120897,6989617828914291200,198564152537411840,3193630964663267185,3170889279941919488,326576475747584,577869889012760914,74383061152825345,3660295715173632,3819053605805359201,4827965453940884803,254230179444960769,3906028668427436293,83689327565111813,599823179707667200,7589409801551151105,2761551001899171841,3342233929319120897,12492651157348864,8151076622028512354,6993651621145047307,355142273090351,8142509247315981359,824440211168310302,266332551444955458,210319087182545157,5189611382244376837,4774660035433398273,17168566209822785537,283357296460034,95138547111266628,4126141687938564864,5980781439711707137,5980781457591763313,284710479593793,3660630691227219,11874]

def w7_15 := unpackStates codebook 96 [3170860714147709448,7989051533517312,3418526172620849249,4831923800004273009,577169129849553564,90145659848622081,595601055057003264,5980781457591763313,284487141294401,3660630691227219,2045197371402366562,2193534910125728256,9399320771705244529,4827860386509123841,357629041902476,95138546624608324,196261726065541888,17312962873546440705,4827860252240186370,4899917941891399978,90444727006174476,2761551000849175296,3342233929319120897,7061675422952219136,8151076622028505762,109055165779112203,4899917505319079537,371634951226355,136870505977402947,352960215515137,4827860352148439378,212022417776771718,5980781416425914369,7061658515055575334,257657356574392366,2193534910119830016,8143050671645592433,284710212104472,82828409960578371,11366751432474659,3198118949023657570,6989617828913570304,1995008]

def w7_16 := unpackStates codebook 96 [323277943996936,6993651621145047307,72886913802981902,283370183356672,8142509237998914417,1761188933603377967,205003943058407747,212603767429681664,27674707730846208,738124489727570,2545097156030455891,12962499063140864,7061693015135527010,14511161071244411583,824473677472006145,11849267973492649841,20919308289856002,5908829364509970771,3338011759688679464,10620051061915779744,189821886918688771,8145728726588481792,112995772501881135,1074575047827538,5908829364476426067,3193896571629600829,7061648147256181439,8142614780899885084,8149387974300889374,773308909711630,1047087257195346,5908829364207919443,8510768655864299553,189821886472479232,8145728726588481792,259644235368132911,5908725959481128530,5836668013255852489,0]

def w7_17 := unpackStates codebook 96 [10736582632688321031,6990596390013001987,6996167214195868300,198265048519475931,8143013287646273121,11056645433825915183,10980060271800643843,819938721914380547,138891612091698033,8146573027273939057,275670662534726033,190120057584664929,108773690799418737,190102274212695665,8149370287356505441,109055076260184450,108756009114209905,1036111053051894113,10480160713161760113,6990392980374450433,259626587889140388,4294752955668817,4827896467639242051,3674938705540153372,3674938679769432391,3746996235152654655,12386286249773097,74312160686047314,8144817100725170944,4702602440405614593,4827859911818018817,5908737010180292902,7971460044947502,6998137524967208530,108756098347917579,2752825277686156897,67075359915265]

def w7_18 := unpackStates codebook 37 [3386755302639796743,336450575205924,368491426461586980,75444111948644353,101387066732393216,23081068366935040,86412959603373080,586620240218226721,73468383772803340,792634655457678848,1585268323048957206,222083761624646443,327873508484101,792723695142505524,2882641312258008628,2667264623139242752,228300395385269507,372957732870882599,2666132101046468609,2161817981309486365,3468897617364136997,937075299542106373,86412968193307648,32985571328035]

def w8_0 := unpackStates codebook 45 [6989873607166005510,73468284671035136,217300992830492928,1443122210997797125,374643198380934146,361136802025111553,504404279304650753,1513210595833545237,146656159464751876,160448433323574020,158478108486599428,159604008393442052,149189434255147780,4251968694789669636,290224890261603076,1585268451813950723,3825244937876866097,4036375355303723780,361173235963856131,286986462363649,226587360631139109,73522366864491805,374924673360999424,4827859935536611625,4827860180349747468,5908737010180292902,7971460044947502,3414022504272953425,290490354309217]

def w9_0 := unpackStates codebook 1 [1121037058566]

def stateIndex : Nat → StateIndex
  | 2 => .block w2_0
  | 3 => .branch [55079760172072, 68852654022592] (.block w3_0) (.block w3_1)
  | 4 => .branch [46817715476918, 55080825657392] (.branch [46800128710704, 46817715476918, 69128605540328] (.branch [37454279874608, 55079760172072, 66103874166720, 70355221733376] (.block w4_0) (.block w4_1)) (.branch [46817711233072, 66103874166720, 68853996068840] (.block w4_2) (.block w4_3))) (.branch [46817715476918, 68303971819496, 70231305224192] (.branch [46817715476918, 56181956484664, 68304240254956] (.block w4_4) (.block w4_5)) (.branch [55079760172072, 66103874166720, 70231338770432, 70319788253184] (.block w4_6) (.branch [56181956484664, 68852654022592] (.block w4_7) (.block w4_8))))
  | 5 => .branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70302205736960] (.branch [46817711233072, 64995229376056] (.branch [33871536760109] (.branch [2303176873000, 46817715476918] (.branch [106863468088, 46817715476918] (.block w5_0) (.block w5_1)) (.branch [4260608598016, 46817715476918, 56181956484664, 68303971819496] (.block w5_2) (.branch [17454780637184] (.block w5_3) (.block w5_4)))) (.branch [37454279874608, 56181956484664, 68855203372992, 69126926808365] (.branch [37454279874608, 46817715476918, 66099578148096] (.block w5_5) (.block w5_6)) (.branch [46729265987584, 46817715476918, 56181956484664] (.block w5_7) (.branch [46817711233072, 55079760172072, 66103874166720, 68855204159472] (.block w5_8) (.block w5_9))))) (.branch [46817715476918, 55081907919928, 64443061540140] (.branch [46817715476918, 55079760172072, 56181956484664, 66103874166720, 70231338770432, 70368727406592] (.branch [46817715476918, 46866671394815] (.block w5_10) (.block w5_11)) (.branch [46817715476918, 55079760172072, 65545387843128] (.block w5_12) (.branch [46817715476918, 55079760174632, 56181956484664, 66103874166720, 70300058253344] (.block w5_13) (.block w5_14)))) (.branch [46817715476918, 56181956484664, 66000794951616] (.branch [46817715476918, 56078877269560] (.block w5_15) (.branch [46817715476918, 56181956484664, 59490694731368] (.block w5_16) (.block w5_17))) (.branch [46817715476918, 56181956484664, 66103874166720, 68299675841837] (.block w5_18) (.branch [46817715476918, 56181956484664, 66103874166720, 69124613649709] (.block w5_19) (.block w5_20)))))) (.branch [46817715476918, 64995229376056, 68855203372992] (.branch [46817715476918, 56181956484664, 68303971819496, 69124645106989, 70300058251296] (.branch [46817715476918, 56181956484664, 66103874166720, 69128941125613, 70231338770432, 70368731594752] (.branch [46817715476918, 56181956484664, 66103874166720, 69124646157741] (.block w5_21) (.block w5_22)) (.branch [46817715476918, 56181956484664, 66103874166720, 70231338770432, 70335491732520] (.block w5_23) (.branch [46817715476918, 56181956484664, 68299675800872, 68303971164096] (.block w5_24) (.block w5_25)))) (.branch [46817715476918, 56181956484664, 68306119565304] (.branch [46817715476918, 56181956484664, 68303971819496, 70231338770432, 70364482756608] (.block w5_26) (.block w5_27)) (.branch [46817715476918, 56181956484664, 69124645106989, 70231338770432, 70364482379712] (.block w5_28) (.branch [46817715476918, 56181956484664, 70231338770432, 70363877389613] (.block w5_29) (.block w5_30))))) (.branch [55079760172072, 56181956484664, 64445335001526, 68303971819496] (.branch [46817715476918, 66103874166720, 69124645106989, 69925859171896] (.branch [46817715476918, 66103874166720, 68299669509160, 70231338770432] (.block w5_31) (.block w5_32)) (.branch [46817715476918, 66103874166720, 70231338770432] (.block w5_33) (.branch [46817715476918, 69128940074285] (.block w5_34) (.block w5_35)))) (.branch [56181956484664, 66103874166720, 69082836564406, 69124646155565] (.branch [56181956484664, 64409910041014, 68303971819496, 70231338770432] (.block w5_36) (.branch [56181956484664, 66103874166720, 68807959566774] (.block w5_37) (.block w5_38))) (.branch [56181956484664, 66103874166720, 69128941125613, 70231338770432, 70319787145654] (.block w5_39) (.branch [56181956484664, 70231338770432] (.block w5_40) (.block w5_41))))))
  | 6 => .branch [46817715476918, 56181930658320] (.branch [37454262304768, 46817715476918, 56181956484664, 66103874166720, 69126926808365] (.branch [1374357381119] (.branch [130290464045, 46817715476918] (.branch [33554431, 46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232] (.branch [30400446] (.block w6_0) (.block w6_1)) (.branch [4327481280] (.block w6_2) (.block w6_3))) (.branch [1099511955456] (.branch [137405407231, 46817715476918, 56181956484664, 66103874166720, 69124645385517] (.block w6_4) (.block w6_5)) (.branch [1244099068498] (.block w6_6) (.block w6_7)))) (.branch [13327290867648, 46817715476918] (.branch [4264870010943, 37454279874608] (.branch [3025066958893, 46817715476918, 56181956484664] (.block w6_8) (.block w6_9)) (.branch [4269164980991] (.block w6_10) (.block w6_11))) (.branch [17489081658367] (.branch [14186787692999, 46817715476918, 66103874166720, 69124645106989] (.block w6_12) (.block w6_13)) (.branch [23551028700745, 46817715476918, 56181956484664] (.block w6_14) (.branch [23553578837631] (.block w6_15) (.block w6_16)))))) (.branch [46817715476918, 47973364779730] (.branch [46729277726720] (.branch [43980486082560, 46817715476918, 64978053701176] (.branch [37454279874608, 46817715476918, 56181956484664, 66103874166720, 69124645385517] (.block w6_17) (.block w6_18)) (.branch [46265409214880, 46817715476918, 56181956484664, 68303971819496, 70231338770432] (.block w6_19) (.block w6_20))) (.branch [46817693663232, 46817715476918, 56181956484664, 68855203372992, 69128941125613] (.branch [46815433494820, 46817715476918, 66103874166720] (.block w6_21) (.block w6_22)) (.branch [46817711233072, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232, 70368744169472] (.block w6_23) (.block w6_24)))) (.branch [46817715476918, 55079760172072, 56181956484664, 66103874166720, 70231338770432, 70264591215575] (.branch [46817715476918, 55079759516672, 56181956484664] (.branch [46817715476918, 52879662521856, 56181956484664, 66103874166720, 69124638774312] (.block w6_25) (.block w6_26)) (.branch [46817715476918, 55079760172072, 56181956484664, 66103874158592] (.block w6_27) (.block w6_28))) (.branch [46817715476918, 55079760174120, 56181956484664, 66103874166720, 70231338770432] (.branch [46817715476918, 55079760172072, 56181956484664, 68302898077632, 70231338770432] (.block w6_29) (.block w6_30)) (.branch [46817715476918, 55081907919928, 66103874166720, 69124645106989, 69126927089087] (.block w6_31) (.branch [46817715476918, 56075126571007] (.block w6_32) (.block w6_33))))))) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232, 70368710626002] (.branch [46817715476918, 56181956484664, 66103874166720, 68850908192182, 69128941125613] (.branch [46817715476918, 56181956484664, 66056628474112] (.branch [46817715476918, 56181956484664, 64443061540140, 66103874166720, 70231338770432, 70368710623232, 70368743137216] (.branch [46817715476918, 56181956484664, 57144532532799, 69128941125613] (.block w6_34) (.block w6_35)) (.branch [46817715476918, 56181956484664, 65545392086974, 66103874166720, 69124645106989] (.block w6_36) (.block w6_37))) (.branch [46817715476918, 56181956484664, 66103874166720, 66107632263160] (.branch [46817715476918, 56181956484664, 66103841652736, 66103874166720, 69124645385517] (.block w6_38) (.block w6_39)) (.branch [46817715476918, 56181956484664, 66103874166720, 68299675800872, 70231338770432] (.block w6_40) (.block w6_41)))) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 69128941122861] (.branch [46817715476918, 56181956484664, 66103874166720, 69123235124480] (.branch [46817715476918, 56181956484664, 66103874166720, 68994386796544, 70335491732520] (.block w6_42) (.block w6_43)) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645066024, 70231338770432] (.block w6_44) (.block w6_45))) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231305224192, 70368736779832] (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 69907471391158] (.block w6_46) (.block w6_47)) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70317225548160] (.block w6_48) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70361597080877] (.block w6_49) (.block w6_50)))))) (.branch [46817715476918, 56181956484664, 68303971819496, 70231338770432, 70368710623232, 70368743792616] (.branch [46817715476918, 56181956484664, 66103874166720, 69126894649344] (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368735789056] (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232, 70368742776832] (.block w6_51) (.block w6_52)) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645109165, 70226841419581] (.block w6_53) (.block w6_54))) (.branch [46817715476918, 56181956484664, 66103874166720, 69128941125613, 70231338770432, 70368710623232, 70368736449576] (.branch [46817715476918, 56181956484664, 66103874166720, 69128941125613, 69131222826989] (.block w6_55) (.block w6_56)) (.branch [46817715476918, 56181956484664, 66103874166720, 70231338770432, 70361595688237, 70364280373053] (.block w6_57) (.block w6_58)))) (.branch [46817715476918, 66103874166720, 69124645106989, 70226835086904] (.branch [46817715476918, 65545253625400, 66103874166720, 69124645106989] (.branch [46817715476918, 56181956484664, 69124645106989, 70231338770432, 70319788259766] (.block w6_59) (.block w6_60)) (.branch [46817715476918, 66103874166720, 68855204208630] (.block w6_61) (.block w6_62))) (.branch [56181956484664, 66103841652736, 66103874166720, 68855192672694, 69128940074285] (.branch [55079760172072, 56181956484664, 66103874166720, 68855192672694] (.block w6_63) (.block w6_64)) (.branch [56181956484664, 66103874166720, 68855204208630, 69128941125613, 70231338770432, 70368710623232] (.block w6_65) (.branch [56181956484664, 66103874166720, 69124645106989, 70231338770432, 70367021160886] (.block w6_66) (.block w6_67)))))))
  | 7 => .branch [46815433494820, 46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232] (.branch [4264870010943, 46729265987584] (.branch [137405407231, 46817715476918, 56181956484664, 65970730172416] (.branch [33554431, 46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231305224192, 70231338770432, 70368710623232] (.block w7_0) (.block w7_1)) (.branch [1244099070674, 46817715476918, 52879662521856] (.block w7_2) (.block w7_3))) (.branch [22037488731712, 46817715476918] (.branch [14186787692999, 23551028700745, 46817715476918, 66103874166720] (.block w7_4) (.block w7_5)) (.branch [35253108348928] (.block w7_6) (.branch [44066385435008, 46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70319788259766] (.block w7_7) (.block w7_8))))) (.branch [46817715476918, 56181956484664, 66103874166720, 68855204208630, 69124645106989, 70231338770432, 70368710623232, 70368742782253] (.branch [46817715476918, 55080834047536] (.branch [46817715476918, 52879662521856, 56181956484664, 66103874166720, 69124645106989, 69126927089087] (.block w7_9) (.block w7_10)) (.branch [46817715476918, 56181956484664, 64444269649846] (.block w7_11) (.branch [46817715476918, 56181956484664, 66099578148096, 66103874166720, 69124645106989, 70231338770432, 70360187794688] (.block w7_12) (.block w7_13)))) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231305224192, 70231338770432, 70368710623232, 70368736779832] (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 69126927089087, 70231338770432, 70361597080877] (.block w7_14) (.block w7_15)) (.branch [46817715476918, 56181956484664, 66103874166720, 69124645106989, 70231338770432, 70368710623232, 70368710631423] (.block w7_16) (.branch [46817715476918, 56181956484664, 66103874166720, 70231338770432, 70361597080877] (.block w7_17) (.block w7_18)))))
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
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11, c5_12, c5_13, c5_14, c5_15, c5_16, c5_17, c5_18, c5_19, c5_20, c5_21, c5_22, c5_23, c5_24, c5_25, c5_26, c5_27, c5_28, c5_29, c5_30, c5_31, c5_32, c5_33, c5_34, c5_35, c5_36, c5_37, c5_38, c5_39, c5_40, c5_41]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11, c6_12, c6_13, c6_14, c6_15, c6_16, c6_17, c6_18, c6_19, c6_20, c6_21, c6_22, c6_23, c6_24, c6_25, c6_26, c6_27, c6_28, c6_29, c6_30, c6_31, c6_32, c6_33, c6_34, c6_35, c6_36, c6_37, c6_38, c6_39, c6_40, c6_41, c6_42, c6_43, c6_44, c6_45, c6_46, c6_47, c6_48, c6_49, c6_50, c6_51, c6_52, c6_53, c6_54, c6_55, c6_56, c6_57, c6_58, c6_59, c6_60, c6_61, c6_62, c6_63, c6_64, c6_65, c6_66, c6_67]
  · simp only [states, stateIndex, StateIndex.entries, List.all_append, Bool.and_true, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, c7_8, c7_9, c7_10, c7_11, c7_12, c7_13, c7_14, c7_15, c7_16, c7_17, c7_18]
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

private def rowInput (r : Fin 46) : Fin 6 → Bool :=
  fun i => ([1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 47, 48, 49, 51, 52, 55, 57, 59, 61, 63][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 46,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 46, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 46,
    (18446743992103125120 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446743992103125120 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 46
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
      have h21 : truthMask < 2 ^ 46 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446743992103125120 : Nat).testBit (tableIndex x)) : False := by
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
  (340282366920938371985970741512081817600 : Nat).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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
  (18446743992103125120 : Nat).testBit (tableIndex x)

lemma dependsLast : ∃ x : Fin 7 → Bool,
    shifted (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ shifted x := by
  exact ⟨fun i => (34 : Nat).testBit i.val, by decide +kernel⟩

lemma restrictedNonconstant : ∃ y y' : Fin 6 → Bool,
    shifted (Fin.snoc y true) ≠ shifted (Fin.snoc y' true) := by
  exact ⟨fun i => (0 : Nat).testBit i.val,
    fun i => (7 : Nat).testBit i.val, by decide +kernel⟩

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

end PEqualNP.Outside.V_meta_112004__k11_aux

theorem PEqualNP.Outside.V_meta_112004__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970741512081817600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970741512081817600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_112004__k11_aux.upper, PEqualNP.Outside.V_meta_112004__k11_aux.lower⟩
