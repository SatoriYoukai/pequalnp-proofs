import PEqualNP.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_114093__k11_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 47 - 1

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

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 47) := by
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

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 47)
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

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 47)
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

def roots : List Nat := [93824992236885, 26828003187097, 107234698599966, 2164795645920, 138538599309312, 140737354137600]

def target : Nat := 140736548313088

def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [(1, 11), (3, 11), (4, 11), (5, 11), (7, 11), (8, 11), (9, 11), (10, 11),
  (29, 11), (0, 12), (3, 12), (4, 12), (7, 12), (8, 12), (10, 12), (1, 19),
  (3, 19), (4, 19), (15, 19), (16, 19), (17, 19), (18, 19), (29, 19), (0, 20),
  (3, 20), (4, 20), (16, 20), (18, 20), (5, 21), (7, 21), (8, 21), (9, 21),
  (13, 21), (15, 21), (16, 21), (17, 21), (27, 21), (10, 22), (18, 22), (7, 23),
  (15, 23), (0, 24), (8, 24), (16, 24), (9, 25), (17, 25), (10, 26), (18, 26),
  (0, 30), (4, 30), (8, 30), (16, 30), (27, 30), (28, 30), (29, 30), (1, 31),
  (4, 31), (10, 31), (18, 31), (27, 31), (28, 31), (29, 31), (1, 32), (4, 32),
  (28, 32), (3, 33), (29, 33), (0, 34), (2, 34), (4, 34), (5, 35), (8, 35),
  (9, 35), (10, 35), (27, 35), (28, 35), (29, 35), (6, 36), (28, 36), (7, 37),
  (29, 37), (0, 38), (8, 38), (10, 39), (10, 40), (13, 41), (15, 41), (17, 41),
  (27, 41), (28, 41), (29, 41), (28, 42), (16, 43), (29, 43), (0, 44), (16, 44),
  (17, 45), (18, 46)]

set_option maxRecDepth 4096 in
private def dictionary_0 : Array Nat := #[31, 481, 1638, 2730, 4096, 5461, 6144, 6553, 7710, 8160, 8191, 122881, 417798, 696330, 1048576, 1392661, 1572864, 1579008, 1579032, 1671193, 1966110, 2088960, 2088991, 2097151, 6316128, 8947848, 10526880, 16777216, 17895697, 18422041, 21053761, 25165824, 25171968, 25172352, 25264513, 26738688, 26836992, 26843545, 31457280, 31457760, 31580160, 31580641, 31588351, 33546751, 34212362, 35791394, 44040192, 44042912, 44736512, 44739242, 44744703, 46131903, 65793003, 67108864, 68424724, 71582788, 88080384, 88085824, 89473024, 89478485, 96468992, 98426333, 100663296, 100669440, 100670976, 101058054, 102236160, 102629376, 102637086, 106954752, 106956384, 107372544, 107374182, 107380735, 109045375, 115795686, 116322030, 121634816, 123690847, 125829120, 127901599, 132120576, 132126720, 132128736, 132638695, 133521397, 133693440, 133799929, 134094846, 134209536, 134214997, 134216089, 134217246, 134217696, 134217727, 1342177281, 2013265921, 6845104134, 8590460936, 11408506890, 17179869184, 17180921872, 17180923920, 17181446160, 17181448208, 17181448216, 18253611025, 22817013760, 22817013781, 22817019221, 22818406421, 22906492245, 22949134357, 25769803776, 25769809920, 25769809944, 25770856464, 25771376640, 25771376664, 25771382808, 25796548632, 25796647321, 25872046104, 25872440862, 25903503384, 25904021503, 26845124633, 27380416537]
set_option maxRecDepth 4096 in
private def dictionary_1 : Array Nat := #[27381995545, 27407260057, 32212254750, 32213833758, 32314891806, 33554432031, 34225520640, 34225520671, 34225528831, 34227609631, 34357641247, 34359738367, 103085506656, 103481868384, 137447344256, 146565761160, 171809177760, 172469780640, 274877906944, 274877913088, 274894688512, 274894690560, 274903077120, 274903079168, 274903079296, 274965991680, 275010027520, 275010031872, 275010033920, 275951649025, 292075606288, 293131517952, 293131522321, 293132570897, 293148299537, 293149413649, 293158361497, 300666067224, 301721458969, 301723031576, 301723031833, 301739809049, 301739874585, 343618355520, 344939560960, 344939561281, 344939566421, 344960614721, 345029039445, 366414397781, 412316860416, 412316866560, 412316866944, 412333641984, 412342026240, 412342026624, 412342032768, 412343605632, 412343703961, 412413335936, 412442696064, 412448980992, 412448987520, 412448989152, 412451078143, 413927473537, 413954316697, 429522950544, 430570477969, 430595643793, 438086664192, 438088243224, 438111836544, 438113409432, 439161985433, 439187151257, 439697276928, 439697283481, 439698855960, 439698856345, 439698954649, 439722449305, 439724022169, 439724120473, 515396075520, 515396076000, 515427533280, 515427539424, 515528196576, 515528202720, 515528204256, 516738253281, 517409341440, 517409341921, 517409349631, 517440922081, 517543559167, 549621596671, 549789370880, 560493234698, 584151204384, 586397254178, 721554505728, 721554508448, 721598548640, 721686629024, 721686634464, 732963012608, 732963015338, 732963020799, 733007751850, 733097230335, 755780029119, 996493237152, 1065216904160, 1065284018144, 1077902576619, 1099511627776, 1099578741760, 1099578743808, 1099599713280, 1099612296192, 1099643753472, 1116759659536, 1120986469396, 1125350120472, 1168302408768, 1172794508356]
set_option maxRecDepth 4096 in
private def dictionary_2 : Array Nat := #[1191048119381, 1374473426176, 1396938118421, 1443109011456, 1443109016896, 1443125793024, 1443176125440, 1443197091840, 1443197097280, 1443197099328, 1443198489941, 1443205485888, 1443230651712, 1443241132032, 1443241137472, 1443241140192, 1443243229183, 1444539274561, 1448746157381, 1460378015056, 1461362627921, 1461450708305, 1465926025216, 1465926029585, 1465926030356, 1465926030656, 1465926030677, 1465926033407, 1465927079253, 1465927423317, 1465942807893, 1465947084117, 1465993139541, 1465997612373, 1466014111040, 1466014111061, 1466015503701, 1466058151253, 1466060240213, 1466060242943, 1468968475992, 1474515967325, 1474517540189, 1511920770432, 1580547964928, 1580573137280, 1580636050752, 1580644441536, 1580680093120, 1603364986325, 1603390152149, 1612491791837, 1615006275040, 1615039832032, 1649267441664, 1649267447808, 1649267449344, 1649334555648, 1649368104960, 1649368106496, 1649368112640, 1649369685504, 1649370078750, 1649389084160, 1649393278464, 1649399562240, 1649399569920, 1649399570400, 1649401659391, 1655709894150, 1666547981824, 1666549030416, 1675037245440, 1675038824472, 1675137916416, 1675139489304, 1681479696384, 1681479704094, 1681481275416, 1681481276958, 1681481670174, 1681580367390, 1681581940254, 1681582333470, 1752346656768, 1752346658400, 1752453613152, 1752453619296, 1752478778976, 1752478785504, 1759191760896, 1759191762534, 1759191769087, 1759299135078, 1759325978623, 1786572179071, 1821177290400, 1889900955360, 1889900957408, 1889917738976, 1897167587046, 1905757523694, 1905757528063, 1924246019584, 1924262797056, 1957431353119, 1992864825344, 1992952911168, 1992965496320, 1992986468160, 1992996953920, 2015681847125, 2015782510421, 2026419257344, 2026419262805, 2026419265054, 2026419265375, 2026540900191, 2026542948191, 2027348301664, 2052323284855, 2061584302080, 2061609474432, 2061684973056, 2061710139264, 2061716430720, 2095407177631, 2130433810368]
set_option maxRecDepth 4096 in
private def dictionary_3 : Array Nat := #[2164663517184, 2164663523328, 2164663525344, 2164680298752, 2164680300800, 2164688683008, 2164688689536, 2164688691168, 2164694974944, 2164694982624, 2164707560096, 2164707565536, 2164730631168, 2164751597568, 2164751603008, 2164751605728, 2164759993792, 2164764180480, 2164764188160, 2164764188640, 2164770473568, 2164770480096, 2164785160000, 2164789354368, 2164795637760, 2164795639776, 2164795643200, 2164795643904, 2164795644160, 2164795644288, 2164795645376, 2164795645440, 2164795645760, 2164795645824, 2164795645920, 2164795645921, 2164795645926, 2164795645951, 2164795768801, 2164796063718, 2164796342250, 2164796694496, 2164797038581, 2164797218784, 2164797317113, 2164797612030, 2164797734880, 2164797734911, 2165869387745, 2166137823201, 2166808911841, 2171238096870, 2171640750054, 2173119236071, 2176204152810, 2181975515104, 2181976563696, 2182917136369, 2183049256928, 2183049256945, 2187480530944, 2187480536405, 2187480539104, 2187480539125, 2187524579317, 2187612659680, 2187612659701, 2187614052341, 2190433320960, 2190434899992, 2190565449696, 2190567022560, 2190567022584, 2192043941881, 2192176062457, 2196875780094, 2197007900640, 2197007900670, 2198217957375, 2198350077951, 2198889037824, 2198889043285, 2198889044377, 2198889045534, 2198889045984, 2198889046015, 2198890618879, 2198891134975, 2198914211839, 2198920626175, 2198933782527, 2198977126399, 2198989709311, 2198996418559, 2199021166560, 2199021166591, 2199023255551, 2233519317024, 4467038634048, 4742990283073, 5863976752469, 6597076082688, 6597472444416, 6700551634944, 6700557951072, 6700583215585, 6700659009126, 6700685852671, 7114485424609, 8356267845222, 8762268090336, 8795965128703, 8796101967872, 8805220384776, 8934077268096, 8942658781184, 8942667729032, 8942685624729, 8959848650904, 9217562417544, 9235799251353, 9235800299929, 9235817142681, 9526818933416, 10970016030696, 10995126804480, 10995787407360, 11167586058240]
set_option maxRecDepth 4096 in
private def dictionary_4 : Array Nat := #[11167596585120, 11167617638881, 11167630797482, 11167720275967, 11512536146401, 11728089819818, 13160583053280, 13194015850495, 15634635219168, 15634652062177, 15660406601976, 17592186044416, 17592187617280, 17592203935744, 17592204460032, 17592212324352, 17592212848640, 17592212881408, 17592275238912, 17592318164992, 17592319279104, 17592319803392, 17593259851777, 17609383809040, 17610439655424, 17610440769553, 17610440773649, 17610457546769, 17610457551121, 17610466498969, 17617974269976, 17619031169048, 17619031228441, 17619031234585, 17619048011801, 17619048012057, 17867081847040, 17867082373376, 17868137693184, 17868154536193, 17868154540289, 17868155584769, 17868155588881, 17868156115225, 17868164536729, 17885317562368, 17885317566464, 17885317566737, 17885317568512, 17885318610944, 17885318615056, 17885318676497, 17885318680849, 17885319135232, 17885319141376, 17885319141400, 17885334339584, 17885334343936, 17885334405377, 17885334409489, 17885335392528, 17885335453696, 17885335453969, 17885335457808, 17885335458048, 17885335458065, 17885335459157, 17885335460113, 17885335460249, 17885335461887, 17885335736597, 17885335982353, 17885335984401, 17885335984409, 17885336015129, 17885336017305, 17885336432927, 17885339668817, 17885342728192, 17885343846673, 17885343848721, 17885343848849, 17885343879569, 17885344370961, 17885344373145, 17885344403729, 17885344405785, 17885344405905, 17885344405913, 17885350195697, 17885380197307, 17885402566929, 17885402830101, 17885405642752, 17885406761233, 17885406762321, 17885407039761, 17885407040853, 17885436121361, 17885437042463, 17885442832247, 17885449682944, 17885450801425, 17885450805233, 17885451360665, 17885451776273, 17885451780095, 17889898860821, 17893907496960, 17893909075992, 17893909076249, 17893909141529, 17893909141785, 17893924280576, 17893925392657, 17893925394705, 17893925394713, 17893925853208, 17893925853464, 17893925912576, 17893925916945, 17893925916953, 17893925918744, 17893925918976, 17893925918993, 17893925919000, 17893925919001, 17893925919129]
set_option maxRecDepth 4096 in
private def dictionary_5 : Array Nat := #[17893925951769, 17893930129753, 17893934241816, 17893934307609, 17893934307737, 17893934340377, 17893934340505, 17893936445881, 17893940656633, 17893997222169, 17894009739288, 17894026582297, 17894030776601, 17894031187807, 17894041196568, 17894041262361, 17894041714687, 17936878207297, 17954059129169, 17954323370321, 17962649590105, 18004529191296, 18005601878401, 18005601884545, 18022756515840, 18022757570576, 18022774411537, 18022774413585, 18022774413713, 18022781688192, 18022782736784, 18022782795776, 18022782800145, 18022782800273, 18022782802304, 18022782802321, 18022783261056, 18022783326609, 18022783326617, 18022783359377, 18022783359385, 18022889757073, 18022890037237, 18022890733567, 18031346450432, 18031348029464, 18031364346129, 18031364872473, 18031364872601, 18031371622784, 18031372736913, 18031373195672, 18031373260824, 18031373261081, 18031373261184, 18031373261201, 18031373261208, 18031373261209, 18031373293977, 18031480215961, 18031901219225, 18031901743513, 18031910164889, 18065735096761, 18108687385057, 18125868306929, 18134458767865, 18606934006705, 18984829190144, 18984847085841, 18984896304128, 18984914195729, 18984918390033, 18989142054165, 19035384255808, 19036456949057, 19053548666880, 19053566562577, 19053566563665, 19053575510425, 19053616829456, 19053633672465, 19053636752704, 19053637801296, 19053637861376, 19053637865745, 19053637866816, 19053637866833, 19053638145365, 19053671945553, 19053681907025, 19053682466809, 19053682884607, 19058112069632, 19058112075093, 19058129965329, 19058129966421, 19058201269589, 19058201548117, 19062140180504, 19062157023513, 19062228327769, 19191085211089, 19534585004032, 19534602899729, 19534602901777, 19534685675008, 19534703566609, 19534718246673, 19543193360665, 19543294025497, 19549635288863, 19603427237713, 19611894415360, 19611895994392, 19611912837401, 19611983615313, 19611984141657, 19611996659224, 19612016058176, 19612017695001, 19612017696601, 19618623725407, 19637789071217, 19644527220599, 19672150908817, 19756981690336, 19756982804448]
set_option maxRecDepth 4096 in
private def dictionary_6 : Array Nat := #[19756983263200, 19756983328736, 19758055432160, 19758055497697, 19775103172608, 19775121068305, 19775121072113, 19775129459089, 19775130016153, 19775192372561, 19775204892176, 19775221735185, 19775235301344, 19775236349920, 19775236349936, 19775236407296, 19775236411665, 19775236415456, 19775236415473, 19775236694005, 19775236874208, 19775236939761, 19775236972537, 19775237390335, 19779692863477, 19779799818229, 19783693107200, 19783694686232, 19783711529241, 19783719917977, 19783825235936, 19783826350065, 19783826808824, 19783826872601, 19783826874361, 19791092981759, 19791093506047, 21990253608960, 21991574732800, 21991574814721, 21991576125461, 21991595786561, 21991664211285, 22013049651221, 22060298485825, 22266205257985, 22283386179857, 22283650421009, 22291976640793, 22335172116480, 22335172198721, 22335188959489, 22335193088320, 22335193169920, 22335193170241, 22335193174337, 22335193175381, 22335194218817, 22335194480981, 22335203656001, 22335203697121, 22335260279105, 22335260542277, 22335261594965, 22335295807327, 22335304319297, 22335306334207, 22352351985664, 22352369881361, 22352373039425, 22352374092113, 22352441464149, 22356668006741, 22360964553049, 22472640512449, 22472640518593, 22506970808320, 22506991862081, 22507002266080, 22507002348001, 22507104329717, 22524183271921, 23056791718881, 23434683744256, 23434704798017, 23434771830080, 23434771912001, 23434773222741, 23438999766341, 23451952829777, 23456158580736, 23456158668117, 23456179639637, 23456180688213, 23456246748501, 23456248059221, 23984561282881, 24016672874335, 24156238249984, 24156259303745, 24156370378720, 24156370460641, 24156371771381, 24173551378417, 24177744633845, 24177845297141, 24568712487265, 24585893409137, 26388279066624, 26388280639488, 26388280737792, 26388296957952, 26388304232448, 26388304330752, 26388305903616, 26388305909760, 26388305910169, 26388377206784, 26388406566912, 26388411187200, 26388412858368, 26388413276160, 26388413284351, 26389889777665, 26389916522905, 26405485776912, 26406534348817, 26406559514641]
set_option maxRecDepth 4096 in
private def dictionary_7 : Array Nat := #[26414048870400, 26414050449432, 26414075707392, 26414075713560, 26415124289561, 26415149455385, 26415659483136, 26415661062168, 26415661154329, 26415661160473, 26415661160857, 26415686320153, 26415686326297, 26415686326681, 26534871664776, 26553108498585, 26553108502681, 26553125280153, 26663183814912, 26664255979777, 26664257552641, 26681410584576, 26681412161552, 26681428480273, 26681429004561, 26681429037329, 26681435754752, 26681436868881, 26681436901649, 26681437421568, 26681437425680, 26681437425920, 26681437425937, 26681437427712, 26681437427985, 26681437427993, 26681437428113, 26681437428121, 26681544380689, 26681544799573, 26681544802303, 26690000519168, 26690002098200, 26690018414865, 26690018941209, 26690018973977, 26690027264280, 26690027329817, 26690027356160, 26690027360529, 26690027362328, 26690027362560, 26690027362577, 26690027362584, 26690027362585, 26690027362713, 26690134317337, 26690555842841, 26690555844889, 26690564233625, 26800595927040, 26800621099392, 26800622764032, 26800622770560, 26801696512385, 26802206539776, 26802231804289, 26802231810433, 26802233377153, 26802233383297, 26802233383321, 26810822265225, 26810823317913, 26818849538048, 26818851117072, 26818867433745, 26818867960081, 26818874710400, 26818875824529, 26818876283280, 26818876348817, 26818876375040, 26818876379409, 26818876381200, 26818876381457, 26818876381568, 26818876381584, 26818876381585, 26818876381593, 26818983336337, 26819412726161, 26819413252505, 26826392574360, 26827441051672, 26827457894681, 26827466217880, 26827466283417, 26827466315800, 26827466316057, 26827466316160, 26827466316177, 26827466316184, 26827466316185, 26827976343552, 26827976349696, 26827976350105, 26827977396240, 26827977916416, 26827977922560, 26827977922584, 26827977922969, 26827978014745, 26827978020889, 26827978021273, 26827985291400, 26827986344088, 26827986409881, 26827993125120, 26827994234880, 26827994239249, 26827994700056, 26827994765336, 26827994765593, 26827994798489, 26828001509376, 26828001515904, 26828001608065, 26828001614233]
set_option maxRecDepth 4096 in
private def dictionary_8 : Array Nat := #[26828002630033, 26828003088408, 26828003088768, 26828003088792, 26828003154329, 26828003180544, 26828003180953, 26828003184913, 26828003186688, 26828003186712, 26828003186969, 26828003187072, 26828003187089, 26828003187096, 26828003187097, 26828003187103, 26828003187193, 26828003188735, 26828003211673, 26828003604895, 26828005292473, 26828007397849, 26828009478553, 26828009478649, 26828009503129, 26828009503225, 26828038838681, 26828038978491, 26828070295961, 26828074490265, 26828074769885, 26828078585880, 26828103850393, 26828104245151, 26828108044697, 26828108464128, 26828110043160, 26828110141849, 26828110143481, 26828110559641, 26828110561279, 26830284888475, 26834445638047, 26834848291231, 26862365022649, 26862497143225, 26896726858201, 26905317310945, 26931082402201, 26931082402297, 26931088693753, 26931189357049, 26931485055481, 27412118739353, 27412154391481, 27414400440729, 27414400441275, 27781049718033, 27831486223680, 27849641689088, 27849668530449, 27849730889041, 27849739834705, 27849773815104, 27849775480832, 27849775486289, 27854231934293, 27927514814873, 27927581924761, 27996207448064, 27996234291609, 27996295533888, 27996305594777, 27996305595865, 27996341246361, 27996341247449, 28000797695453, 28037674016256, 28063450111512, 28330805534481, 28408014280985, 28408121237337, 28477243785216, 28477270628761, 28477344456192, 28477371292057, 28477371293593, 28477377583513, 28477377585049, 28483713079705, 28483713081247, 28545990105497, 28546094964697, 28552942583808, 28552969420800, 28553074712544, 28553076285408, 28553076383712, 28554685423585, 28571196194816, 28571223036177, 28571223038353, 28571328323552, 28571329437681, 28571329994720, 28571329994737, 28578844516320, 28578846187512, 28579812972825, 28579918258144, 28579919929337, 28580323000320, 28580324579352, 28580349843865, 28580349845497, 28580356135417, 28580412200273, 28580421147033, 28580421148121, 28580425244184, 28580450507161, 28580450508697, 28580455129056, 28580456243185, 28580456701944, 28580456792064, 28580456798617, 28580456800224]
set_option maxRecDepth 4096 in
private def dictionary_9 : Array Nat := #[28580456800249, 28580457218047, 28587168104448, 28587168112639, 28587194947993, 28587194949631, 28587301904383, 28587302322175, 28889052723481, 29027028547993, 29027160668569, 29061520398745, 29061522504121, 29061526714873, 31131294613825, 31131296186689, 31226053908889, 31269270438337, 31295041821145, 32985348833280, 32985348956160, 32985380413440, 32985381986304, 32985481076736, 32985482649600, 32985483042816, 32986691133441, 32987362099200, 32987362222081, 32987364188191, 32987393679841, 32987496316927, 33019574476831, 33090447728737, 33159171399841, 33261332062465, 33278512984337, 33287103445273, 33330288394240, 33330309448001, 33330319974400, 33330319974721, 33330422609237, 33347501420881, 33399307886977, 33425072953753, 33425072978329, 33425079269785, 33425179933081, 33425475631513, 33500776489440, 33502118666721, 33502758174720, 33502758298081, 33502779228481, 33502783439233, 33502789632480, 33502789754880, 33502789755361, 33502789761505, 33502789763071, 33502791328225, 33502791721471, 33502823967723, 33502890418657, 33502890813415, 33502892392447, 33519970677233, 33528158484985, 33528527978496, 33528554822041, 33528559559137, 33528561138169, 33528662196223, 33535002010111, 34063282990059, 34429932270913, 34451306444117, 34602368497121, 35150144479200, 35150144602080, 35151486779361, 35152025616384, 35152057197025, 35152157745120, 35152157868001, 35152159834111, 35158499649511, 35177929244665, 35184237871104, 35184238002175, 35184269459455, 35184271032319, 35184370122751, 35184372088831, 35184406298624, 35195110162442, 35736309072386, 35744865320960, 35744899533322, 35744967958046, 35762080455194, 35916708711082, 36844478275082, 36865886002718, 36865887051294, 36865954422302, 37210825563999, 37359905152992, 37359905808362, 37383431135232, 37385677185026, 37969792598016, 37969828389410, 37969837337258, 37969899972198, 37969926815743, 38116394150570, 39142622897766, 39550472830946, 39582320181247, 42436867023458, 44678976801418, 46179488366592, 46179489062912, 46179533103104, 46179621183488, 46179622576128]
set_option maxRecDepth 4096 in
private def dictionary_10 : Array Nat := #[46190896873472, 46190897569802, 46190898962463, 46190941612714, 46191031091199, 46213714583583, 46326098864264, 46362706747562, 46740026337802, 46775048774186, 46901087611552, 46903905657506, 46912451379200, 46912452078250, 46912460327048, 46912485591562, 46912495422112, 46912496115712, 46912496118442, 46912496123903, 46912497511103, 46912517172203, 46912567701230, 46912584198826, 46912585596927, 46929677040314, 46935313132223, 47187390806954, 47257435679723, 47645459133781, 48012074860202, 48085290626798, 48344284012512, 48344284708832, 48355560390656, 48355605129898, 48355692519392, 48355693215722, 48355694608383, 48378377404416, 48378378108927, 48378422149119, 48378510229503, 48378511622143, 51379534752490, 53630201305369, 53630234991387, 55855163847475, 58080092703563, 62564278573465, 62564312259483, 63771737038848, 64064868561169, 64211398531481, 64211434322329, 64213680232857, 64213680372123, 64504700054186, 64797768941568, 64797795785113, 64797813680810, 64797831576507, 64797903159295, 65966026889625, 65966133985275, 65970626084863, 68169786712064, 68169855131648, 68182472384523, 68514726273345, 68697899917803, 68904070933163, 69239098827747, 69247623495680, 69247689288683, 69247757713407, 69264870210555, 70347268030443, 70368675758079, 70368744177664, 70368812597248, 70368813121536, 70368833568768, 70368846151680, 70368877608960, 70385992470544, 70390220324884, 70394582931480, 71468324230144, 71472618144772, 71489730641920, 71489731694608, 71489797755904, 71489799061504, 71489799066644, 71489799068692, 71489799590932, 71489820038164, 71489820120405, 71489832621076, 71489833279006, 71489864078356, 71489864859647, 71491141243925, 71498320576512, 71498322155544, 71498389001236, 71498389527580, 71764693751060, 71765750715669, 71811942585664, 71833328025600, 71833396450324, 71833416111424, 71833417422164, 71834670202880, 71834670208341, 71834738627604, 71834738627925, 71834759599445, 71834759681365, 71902141095316, 71979455225308, 72018113601024, 72039486455808, 72039554880532, 72039587126784, 72039588437524]
set_option maxRecDepth 4096 in
private def dictionary_11 : Array Nat := #[72048178896412, 72050292301342, 72050292825630, 72050326511134, 72533539823584, 72533541134304, 72554882531328, 72554950956052, 72555014660064, 72555015970804, 72556326690805, 72556358148085, 72563604594656, 72563606429692, 72567701643263, 74766862270464, 74771354370052, 74789607981077, 75939585196032, 75939656778820, 75939674674517, 75956837700692, 75957910389845, 76214551467332, 76215608427845, 76232716713984, 76232716997973, 76232788301141, 76232789349717, 76232805078357, 76232806192469, 76523807983204, 76936150015972, 76954378461173, 76954403626997, 87961015484416, 87983480176661, 88254061740032, 88254079635729, 88254130159616, 88254147006737, 88254151201041, 88258374865173, 88391627905425, 89082001953812, 89083058918421, 89353658635537, 89357868335104, 89357869387792, 89357886230801, 89357895178649, 89357936759828, 89357952226560, 89357953340689, 89357953537300, 89357953597440, 89357953601809, 89357953602580, 89357953602837, 89357957797141, 89357957813589, 89357995545877, 89357996236703, 89358001837333, 89358002552831, 89366459848728, 89366476691737, 89366544063773, 89422382306641, 89426587811840, 89426605707537, 89426656236564, 89426673079573, 89426675897664, 89426677011793, 89426677208404, 89426677273941, 89426941515093, 89495400947093, 89907742973717, 90045063102464, 90045089388945, 90045148370197, 90045165084180, 90045188939648, 90045190315925, 90143979479008, 90143980855281, 90148142317568, 90148227585301, 90148274446304, 90148275560433, 90148275757044, 90148275822581, 92358976733184, 92358978125824, 92358994624512, 92359045152768, 92359064813568, 92359066206208, 92359066211669, 92359066730496, 92359074594816, 92359099760640, 92359108853760, 92359110246400, 92359110942720, 92359110950911, 92360408383489, 92364614221829, 92376246079504, 92377231736849, 92377319817233, 92381793746944, 92381794861073, 92381795057684, 92381795139584, 92381795139605, 92381795143701, 92381795145045, 92381795835935, 92381811916821, 92381816111445, 92381862248469, 92381866443861, 92381883219968, 92381883219989, 92381883225429]
set_option maxRecDepth 4096 in
private def dictionary_12 : Array Nat := #[92381927260181, 92381927268341, 92381927964671, 92384836540440, 92390385598493, 92390385604637, 92450518810709, 92633944117504, 92635017855233, 92652108251136, 92652126146833, 92652126425361, 92652135094681, 92652176674832, 92652193517841, 92652196335872, 92652197450001, 92652197724160, 92652197728272, 92652197728512, 92652197728529, 92652197729621, 92652231285009, 92652241768721, 92652242467225, 92652242468863, 92656671653888, 92656673046549, 92656689549585, 92656689828117, 92656761131285, 92656761132373, 92660699764760, 92660716607769, 92660788189465, 92703916294144, 92703937347905, 92704005767168, 92704005767489, 92704005772629, 92708232577349, 92721185640785, 92725391130624, 92725392523605, 92725413495125, 92725413499221, 92725480603989, 92725480609109, 92771391461760, 92789547204608, 92789573491089, 92789636682001, 92789645072785, 92789679331712, 92789680717824, 92789680724369, 92794137172373, 92875848499681, 92897222672885, 93103393688245, 93458577839104, 93479963197440, 93480031622164, 93480052670464, 93480052675604, 93481305374720, 93481306767381, 93481373799444, 93481373881365, 93481394852885, 93481394853205, 93531860714564, 93532916630597, 93550024851456, 93550026245205, 93550097548373, 93550097552469, 93550114325589, 93550114329941, 93751709357329, 93755914846208, 93755932741905, 93755983270932, 93756000113941, 93756004319232, 93756004323601, 93756004324372, 93756004324629, 93756268565781, 93802085744640, 93802173830464, 93802175217664, 93802175223104, 93803517400385, 93807722889216, 93807811315013, 93807811319109, 93807812363589, 93807812367701, 93820339355648, 93820357251345, 93820427441472, 93820428555601, 93820428828672, 93820428833041, 93820428834112, 93820428834129, 93823650059604, 93824723801429, 93824902758400, 93824902758421, 93824902758721, 93824902759492, 93824902762496, 93824902762769, 93824902763540, 93824902763840, 93824902763861, 93824902764544, 93824902766591, 93824902840321, 93824903036932, 93824903806976, 93824903811088, 93824903872529, 93824904069140, 93824904151040, 93824904151061]
set_option maxRecDepth 4096 in
private def dictionary_13 : Array Nat := #[93824904156501, 93824904331264, 93824904847391, 93824906969152, 93824919535616, 93824919539968, 93824919601409, 93824920588560, 93824920649728, 93824920653840, 93824920654080, 93824920654097, 93824920655189, 93824920932629, 93824920933717, 93824923730240, 93824923811840, 93824923812161, 93824923817301, 93824924864849, 93824925122901, 93824925128021, 93824927924224, 93824929042705, 93824929601945, 93824934339041, 93824947497642, 93824969867264, 93824969872384, 93824970130436, 93824970920976, 93824971177984, 93824971182096, 93824971183104, 93824971183124, 93824971183445, 93824971265045, 93824971265365, 93824974062656, 93824974340096, 93824974341188, 93824974345557, 93824975393876, 93824975455317, 93824975459669, 93824986649856, 93824987763985, 93824987960596, 93824988020736, 93824988025105, 93824988025876, 93824988026133, 93824990838784, 93824990843136, 93824990843904, 93824990844224, 93824990844245, 93824990926145, 93824991122756, 93824991184197, 93824991188309, 93824991892816, 93824991952896, 93824991957265, 93824991958336, 93824991958353, 93824992149504, 93824992154644, 93824992154944, 93824992154964, 93824992220501, 93824992231424, 93824992231445, 93824992231745, 93824992232516, 93824992232789, 93824992235536, 93824992235776, 93824992235793, 93824992236544, 93824992236564, 93824992236821, 93824992236864, 93824992236881, 93824992236884, 93824992236885, 93824992236895, 93824992237045, 93824992237431, 93824992238933, 93824992239069, 93824992239455, 93824992239605, 93824992239615, 93824992277845, 93824992376151, 93824992761173, 93824992763221, 93824992763229, 93824992793949, 93824992892255, 93824992933205, 93824992933215, 93824992935935, 93824994342261, 93825000625493, 93825000627541, 93825000627669, 93825000658389, 93825001149781, 93825001182549, 93825001184733, 93825002722645, 93825002722805, 93825002763605, 93825002763765, 93825002766335, 93825003419135, 93825003421696, 93825004737556, 93825005395486, 93825010132582, 93825025791317, 93825025793365, 93825025793877, 93825025922903, 93825026315605, 93825026446677]
set_option maxRecDepth 4096 in
private def dictionary_14 : Array Nat := #[93825026449247, 93825027888469, 93825027889013, 93825028027733, 93825028028279, 93825028030463, 93825028585343, 93825034179925, 93825034870751, 93825034878976, 93825034884416, 93825034887136, 93825035997457, 93825036194836, 93825036271616, 93825036277077, 93825036279125, 93825036279797, 93825036449783, 93825036801365, 93825036836861, 93825036935167, 93825036967936, 93825036973397, 93825036975581, 93825036975967, 93825036976117, 93825036976127, 93827273938263, 93833492692992, 93833494272024, 93833511115033, 93833561644060, 93833580780864, 93833582171477, 93833582173525, 93833582173533, 93833582353752, 93833582690304, 93833582695765, 93833582695773, 93833582696472, 93833582697821, 93833591086429, 93833591119325, 93833616252253, 93833616383839, 93833626738013, 93833626910719, 93835729655135, 93836400743775, 93859354072437, 93859486193013, 93962341711872, 93962366884224, 93962367998353, 93962410138644, 93962431190357, 93962431192405, 93962431192533, 93962435304852, 93962438188480, 93962439573504, 93962439578965, 93962439579093, 93962439580032, 93962439581141, 93962440105429, 93962440138205, 93962473135573, 93962473838976, 93962475230549, 93962475232725, 93962475233269, 93962475929599, 93970931646464, 93970958391704, 93971021124949, 93971021651293, 93971029515733, 93971030040029, 93971557998045, 93996701450240, 93996732908000, 93996790928725, 93996790928885, 93996801414645, 93996801416693, 93996834969077, 93996834971637, 93997462017525, 94008367209984, 94029852532244, 94031163252245, 94134248752757, 94301498728209, 94374658572288, 94374676470033, 94374748050773, 94374748052821, 94374748053333, 94374759243264, 94374760554004, 94374777134865, 94374780215104, 94374781599744, 94374781605205, 94374781605717, 94374781607424, 94374781607765, 94374782132053, 94374782263135, 94374789996373, 94374790700544, 94374792090965, 94374792093525, 94374792093685, 94374792790015, 94376895534935, 94383248506880, 94383337985365, 94383338511709, 94383350750744, 94383371542357, 94383372066653, 94385395990528, 94385395998238, 94385485469013]
set_option maxRecDepth 4096 in
private def dictionary_15 : Array Nat := #[94385485471583, 94385485995871, 94385519026015, 94385519681375, 94409018310656, 94409107789141, 94409107789685, 94409125267040, 94409143441269, 94409143443317, 94409151829877, 94409151832053, 94411300012032, 94411300013670, 94411389490517, 94411389491063, 94411389493247, 94411425281911, 94411434229759, 94443243134869, 94512097525760, 94512187004245, 94512195395029, 94512220561237, 94512223362944, 94512228949973, 94512231047125, 94523640250368, 94523729723392, 94523772379104, 94523773771744, 94525115949025, 94529409861605, 94529409867749, 94541893861376, 94541983338769, 94542025990112, 94542027104241, 94542027382752, 94542027382769, 94545247215584, 94545248608244, 94546320957408, 94546322350069, 94546457264128, 94546457272288, 94546457272309, 94546458318864, 94546458656789, 94546458664949, 94546475159825, 94546482436480, 94546483544064, 94546483550609, 94546488803809, 94546501307040, 94546525688852, 94546545349952, 94546546737152, 94546546742613, 94546546744661, 94546546745333, 94546555131221, 94546555133397, 94546555133941, 94546557228533, 94546557231093, 94546557935104, 94546559238144, 94546559245844, 94546564499044, 94546580297045, 94546580299605, 94546580299765, 94546582394741, 94546582396917, 94546584477589, 94546588688341, 94546589384704, 94546589392864, 94546589392885, 94546589474785, 94546589671396, 94546590441456, 94546590506976, 94546590506993, 94546590703584, 94546590703604, 94546590769141, 94546590777344, 94546590782805, 94546590783477, 94546590783889, 94546590784981, 94546590785044, 94546590785365, 94546590785504, 94546590785521, 94546590785524, 94546590785525, 94546590785535, 94546590826485, 94546590924791, 94546591309813, 94546591342589, 94546591440895, 94546591481845, 94546591481855, 94548872486903, 94555047198720, 94555048777752, 94555136677205, 94555137203549, 94555179327456, 94555180720117, 94555180900344, 94555181244413, 94557284163583, 94557328203775, 94557865771008, 94557865779199, 94557955249493, 94557955252223, 94557999292415, 94557999988735, 96024017597781, 96024149718357, 96058419970048]
set_option maxRecDepth 4096 in
private def dictionary_16 : Array Nat := #[96058426286176, 96058509448533, 96058511553909, 96058519975413, 96058545239927, 96058554187775, 96610414851959, 96745748266997, 96757117452288, 97196747364761, 97196814735769, 97878103921684, 98154055570709, 98300527116288, 98300553959833, 98300595541012, 98300621331869, 98369273436569, 98369345002973, 98850309773721, 98850410700701, 98953388988825, 98953496207357, 101155069755392, 101155096592384, 101155159228416, 101155168174080, 101155203825664, 101177888718869, 101177913884693, 101187015524381, 101448299696401, 101594767032320, 101594793875865, 101594856505344, 101594865179033, 101594865457561, 101594900830617, 101594901109145, 101599357557149, 102284744580124, 102620995780608, 102621022617600, 102621022621969, 102621064729620, 102621085259093, 102621085783381, 102621085816149, 102621089993748, 102621092255040, 102621093647701, 102621093680469, 102621093926208, 102621094199296, 102621094204757, 102621094206805, 102621094206941, 102621127759189, 102621129299285, 102621129572352, 102621129856341, 102621129995605, 102621129998335, 102629585715200, 102629612558360, 102629675193685, 102629675720029, 102629684139349, 102629684141405, 102630212621661, 102698600470937, 102698672053661, 102735716146624, 102758434734080, 102758461577600, 102758524212565, 102758532603349, 102758533158229, 102758533160405, 102759069504981, 102763024980377, 102763096563161, 102767123095005, 102767561539584, 102767588383129, 102767630490652, 102767651018069, 102767651544413, 102767655755165, 102767658016192, 102767659408853, 102767659687385, 102767659958272, 102767659963733, 102767659964825, 102767659965917, 102767695617501, 102767695757311, 103170883575637, 103179475607389, 103317449334749, 103319865401312, 103319867351008, 103342550286336, 103342577123328, 103342639764821, 103342648710485, 103342682415072, 103342683807733, 103342684086240, 103342684364789, 103347140532633, 103347247767545, 103351274299389, 103351677091840, 103351703935385, 103351766570325, 103351775518173, 103351809220576, 103351810613237, 103351810891769, 103351811170301, 103354057220095, 103354193010688, 103354227220480, 103871602352609, 104820019036160, 104820050616320]
set_option maxRecDepth 4096 in
private def dictionary_17 : Array Nat := #[104820108514645, 104820108555605, 104820119041365, 104820119565653, 104820152595797, 104820153251157, 104820779644245, 104991917733365, 104992488816640, 104992520397281, 104992578295125, 104992588822005, 104992623034367, 105001179282941, 105541707104245, 105542378192885, 105553082056703, 105553116266496, 105553117839360, 105553118232576, 105553184686080, 105553216929792, 105553217323008, 105553218895872, 105553218902016, 105553218903582, 105553239867392, 105553244061696, 105553248387072, 105553250353152, 105553250476032, 105553250484223, 105559559110662, 105570398765056, 105570398769168, 105578886070272, 105578887649304, 105578988699648, 105578988705816, 105585328521216, 105585330100248, 105585330487326, 105585330493470, 105585330495006, 105585431150622, 105585431156766, 105585431158302, 105965560928640, 105991337023896, 106113712130570, 106135119858206, 106135119862302, 106135186972190, 106652730528768, 106674102730752, 106674171155476, 106674205360128, 106674205365268, 106682795301916, 106684909229086, 106684909231134, 106684942786078, 106996348884288, 107017834206548, 107019144926549, 107202383708160, 107202484379136, 107202486337536, 107202486345216, 107208826159104, 107208927217158, 107208927223302, 107208928790022, 107208928796190, 107217517678094, 107217518730782, 107223961181716, 107226108139030, 107228256149016, 107234595962880, 107234595969024, 107234595970590, 107234597015568, 107234597535744, 107234597541888, 107234597541904, 107234597541912, 107234597543454, 107234597928990, 107234597935134, 107234597936670, 107234622707736, 107234630175242, 107234631227930, 107234631491102, 107234663076864, 107234664382464, 107234664387604, 107234664651800, 107234664912920, 107234664913948, 107234665045534, 107234696626176, 107234696633856, 107234697020934, 107234697027102, 107234697944596, 107234698205208, 107234698206720, 107234698206744, 107234698468892, 107234698592256, 107234698593822, 107234698597396, 107234698598400, 107234698598424, 107234698599452, 107234698599936, 107234698599956, 107234698599960, 107234698599966, 107234698599967, 107234698600062, 107234698600447, 107234698624542, 107234698722847, 107234700705342, 107234702810718]
set_option maxRecDepth 4096 in
private def dictionary_18 : Array Nat := #[107234704891422, 107234704891518, 107234704915998, 107234704916094, 107234709085726, 107234709126846, 107234713337598, 107234715377182, 107234719571486, 107234719653727, 107234723765790, 107234723864479, 107234727960094, 107234728083456, 107234729662488, 107234730057246, 107234730057726, 107234730180126, 107234730180607, 107235772341791, 107236040777247, 107236711865887, 107269060435518, 107303422271070, 107312012723814, 107337777815070, 107337777815166, 107337784106622, 107337809272446, 107338180468350, 107406497291806, 107406507777726, 107407168380606, 107475231448830, 107509576506910, 107509593284382, 107509607964190, 107510650248734, 107510650248991, 107578193346560, 107578281432384, 107578295983646, 107578316955166, 107578316955486, 107578327440926, 107578327441246, 107579535523840, 107579535529301, 107579638160926, 107579638161247, 107579659132767, 107579659214687, 107646912823296, 107646937995648, 107647015460382, 107647040626206, 107647040626590, 107647046917662, 107647046918046, 107648626073503, 107715734937118, 107715764297694, 107717779783680, 107717882413056, 107717911912416, 107717913485280, 107717913878496, 107724354363360, 107724354756582, 107739386748896, 107739388714996, 107743681716192, 107743683682296, 107749992038400, 107749993617432, 107750018783640, 107750081434964, 107750094675486, 107750094675966, 107750100967038, 107750115647006, 107750115647326, 107750119841310, 107750119841694, 107750124167136, 107750125477876, 107750125740000, 107750125740024, 107750126125056, 107750126132766, 107750126133216, 107750126133246, 107750126256127, 107751436853247, 107751468310527, 107752005304320, 107752005312511, 107752107941406, 107752107941887, 107752139399167, 107752139522047, 109433723960862, 109468217916990, 111632749321758, 111675965851206, 111701737234014, 111977687310175, 111977688883039, 112150186033152, 112150186450944, 112150293405696, 112150294978560, 112150318571520, 112150320242688, 112157031137280, 112157031555078, 112157033226271, 112157138511462, 112157165355007, 112184411971615, 112260117061734, 112741182759462, 113323087914052, 113616219436373, 113806003299846, 113831768366622, 113831768391198, 113831774682654]
set_option maxRecDepth 4096 in
private def dictionary_19 : Array Nat := #[113831799848478, 113832171044382, 113902640064096, 113909377794048, 113909378213478, 113909449376836, 113909478852102, 113909484750432, 113909485166592, 113909485168230, 113909485174374, 113909485174783, 113909486741094, 113909486839423, 113909494116078, 113909510334054, 113909510432743, 113909512011775, 113918611973742, 113926666090102, 113934853897854, 113935147597824, 113935250234910, 113935254972006, 113935256551038, 113935281815551, 113936865584767, 114047460992742, 114056050929390, 114184379856742, 114202616690551, 114314981679072, 114314982096864, 114321694654464, 114321802028646, 114321826783200, 114321827200998, 114321828872191, 114323412641767, 114347598577662, 114349075070976, 114349075496959, 114349182451711, 114349184024575, 114349207617535, 114349209288703, 116168775868062, 116548345700352, 117281308715690, 118229814877726, 118229825404446, 118230486007326, 118402182021120, 118402226760362, 118402284658206, 118402295185086, 118402316238847, 118745913540606, 118747234746367, 120946394849280, 120946395373568, 120946413264896, 120953661480966, 120962251939854, 120962253053983, 121683850488494, 122627876126238, 122706115094118, 122714705553006, 122843446640640, 122843562436326, 122843579279335, 122843580858367, 122852036575232, 122852045523080, 122852143949414, 122852152897262, 122852170792959, 122869333819134, 123118457126886, 123127047585774, 123145283895295, 123145284419583, 123145404940288, 123145421783040, 123178590339103, 123438433828864, 123438451724561, 123438452248849, 123438536458240, 123438553305361, 123438567985425, 123447042185497, 123447143242009, 123453485027615, 123576000649617, 124542359901461, 124606788605265, 124826884644382, 124826901487134, 124826916101662, 124827958386206, 124827958451743, 125077081753351, 125087820750609, 125094262675223, 125102733656064, 125102734708752, 125102735235096, 125102751551761, 125102752078105, 125102760499609, 125102818923797, 125102819450141, 125102836293150, 125102851104512, 125102852218641, 125102853070366, 125102853070622, 125102853128192, 125102853132561, 125102853135902, 125102853136159, 125102857264670, 125102857330463, 125102857346911, 125102861458974, 125102861524767]
set_option maxRecDepth 4096 in
private def dictionary_20 : Array Nat := #[125102861557663, 125102867750430, 125102867816223, 125102867873791, 125171453132800, 125171454711832, 125171471554841, 125171542332753, 125171542859097, 125171555769886, 125171572612895, 125171576741726, 125171576807263, 125171841048415, 125240172609536, 125240174188568, 125240198896017, 125240199420313, 125240275246622, 125240292089631, 125240300412830, 125240300478367, 125328351567840, 125328353599473, 125343251824640, 125343253403672, 125343269720337, 125343270246681, 125343278635417, 125343354461726, 125343371304735, 125343383953376, 125343385067505, 125343385591801, 125343385919486, 125343385985023, 127543348822016, 127543438295040, 127543451451392, 127543472504832, 127543482990592, 127566167883797, 127566268547093, 127576903254016, 127576904646677, 127576905220126, 127576905302047, 127577026936863, 127577026944863, 127836604027153, 127845070274560, 127845071853592, 127845088696601, 127845159751953, 127845160278297, 127845172910104, 127845193554201, 127845193957376, 127845193963801, 127851799992607, 127888412066113, 127920523657567, 127982536038809, 127982643403161, 128126694672927, 129009274847232, 129009293267217, 129009364325717, 129009364850005, 129009364981077, 129009377476608, 129009377481748, 129009394323729, 129009396487488, 129009397880149, 129009398011221, 129009398453568, 129009398530048, 129009398535509, 129009398537557, 129009398538079, 129009406924117, 129009408365909, 129009408933888, 129009409021269, 129009409062229, 129009409064959, 129011511940439, 129017864781824, 129017954260309, 129017954786653, 129017967417368, 129017988470101, 129017988472157, 129020012265472, 129020014231582, 129020101743957, 129020102399327, 129020102401375, 129020135953759, 129020135956319, 129146845879765, 129155437911517, 129224828518400, 129224917991424, 129224931155486, 129224952127006, 129224952208926, 129224962612766, 129224962694686, 129226170695680, 129226172088341, 129226273332766, 129226273414687, 129226294386207, 129226294386527, 129294997079647, 129294997085791, 129500780167168, 129500781746200, 129500798589209, 129500869644561, 129500870170905, 129500882804254, 129500899647263, 129500903857694, 129500903857951, 129501168099103]
set_option maxRecDepth 4096 in
private def dictionary_21 : Array Nat := #[129536337338176, 129544120387399, 129559030661120, 129559120139605, 129559133298176, 129559153696597, 129559154349397, 129559154351957, 129561178144768, 129561267623253, 129561279202822, 129561301309271, 129561301311319, 129561301833559, 129561301835615, 129563075615001, 129563180883801, 129567744286557, 129568528539166, 129568549592926, 129569602280990, 129569623334751, 129569768079360, 129569768087391, 129569769658392, 129569770127391, 129569770135391, 129569784862976, 129569785975057, 129569786494976, 129569786501401, 129569789133121, 129569802291722, 129569836504084, 129569856165184, 129569857552384, 129569857557845, 129569857559893, 129569857560415, 129569858082133, 129569858084189, 129569858213215, 129569858215775, 129569868750336, 129569870708736, 129569870716446, 129569870716767, 129569870798367, 129569870798687, 129569873348166, 129569874927198, 129569887493918, 129569887559198, 129569887559455, 129569889714176, 129569889722176, 129569891112277, 129569891114837, 129569891243863, 129569891245919, 129569891360601, 129569891639133, 129569891687966, 129569891688286, 129569891753823, 129569891762176, 129569891767637, 129569891768159, 129569891768601, 129569891769693, 129569891769886, 129569891770143, 129569891770176, 129569891770197, 129569891770206, 129569891770207, 129569891770367, 129569891811167, 129569893875583, 129569900158815, 129569900191711, 129569900199936, 129569901598037, 129569902173726, 129569902255967, 129569902256127, 129569902296927, 129569902297087, 129595663144823, 129604253605759, 129604385726335, 129638321757726, 129638353297311, 129707207032832, 129707232205184, 129707296511317, 129707304902101, 129707309669918, 129707330723679, 129707334836126, 129707339112415, 129707341209567, 129708144467936, 129708146515936, 129730829352960, 129730918831445, 129730931982336, 129730953041237, 129730961481696, 129730962874357, 129730963447776, 129730963529717, 129733110489079, 129734988013536, 129734990061561, 129739553464317, 129740327231006, 129740356722656, 129740358770686, 129741400972830, 129741430464480, 129741432512511, 129741566771200, 129741593581977, 129741656249685, 129741665164765, 129741669408286, 129741690462047]
set_option maxRecDepth 4096 in
private def dictionary_22 : Array Nat := #[129741690462207, 129741694640031, 129741698850783, 129741698899936, 129741700292597, 129741700538361, 129741700816893, 129741700866046, 129741700931583, 129741700939776, 129741700945237, 129741700947486, 129741700947807, 129741700947936, 129741700947957, 129741700947966, 129741700947967, 129741700988927, 129742361550847, 129742497341440, 129767472324631, 130035628863761, 130042367013143, 131208298102784, 131208387581269, 131208387720533, 131208405475328, 131208423372117, 131208423896405, 131208431760725, 131208432317781, 131210579804160, 131210580221958, 131210669282645, 131210669421911, 131210669978975, 131210705074039, 131210714021887, 131245031257463, 131501689103974, 131519925937783, 131760326670167, 131768917131103, 131769049251679, 131777639704423, 131792538924917, 131794695356416, 131794713252113, 131794731147810, 131794784834901, 131794784974711, 131794797467158, 131794802730598, 131794803783286, 131794818520919, 131794819094368, 131794819512166, 131794820487029, 131794820620288, 131794820621926, 131794820625749, 131794820626295, 131794820628343, 131794820628479, 131794821150583, 131794821183359, 131794829014903, 131794829047799, 131794829574143, 131803285291008, 131803374769493, 131803387928094, 131803392665190, 131803394244222, 131803408981855, 131803410560887, 131803411087231, 131803419508735, 131929986269173, 131932134309888, 131932223788373, 131932241684070, 131932259579767, 131932266438624, 131932266856422, 131932267831285, 131932267970551, 131932268527615, 131940858429439, 131941386387455, 131941395333120, 131941422170112, 131941497962496, 131941523226624, 131941529518080, 131975220264991, 132234654748945, 132381092610048, 132381119453593, 132381195239424, 132381220116889, 132381220510105, 132381226408345, 132381226801561, 132387561904537, 132387562297759, 133338333446144, 133338360287505, 133338418713877, 133338436080660, 133338461339648, 133338461345045, 133407187113301, 133484926048665, 133485027106205, 133622875029504, 133622901866496, 133622977666590, 133623002832414, 133623002930718, 133623009123870, 133623009222174, 133624588377631, 133898826678272, 133898828257304, 133898853519633, 133898853521689, 133898929315358]
set_option maxRecDepth 4096 in
private def dictionary_23 : Array Nat := #[133898946158367, 133898954579486, 133898954579743, 133967648792094, 133967680347999, 134003107536768, 134025555057041, 134025656115093, 134030386895257, 134030487953305, 134035294527006, 134035319791518, 134036292475281, 134036368268830, 134036393533343, 134036802502656, 134036804081688, 134036829346201, 134036887770389, 134036896718237, 134036905139742, 134036921982751, 134036928339840, 134036930009497, 134036930011033, 134036930305950, 134036930396160, 134036930402713, 134036930403870, 134036930404255, 134036936300953, 134036936695711, 134036936720383, 134105548822937, 134105654075359, 134106190979040, 134106193043424, 134128739557344, 134128741621749, 134133466110361, 134133573459961, 134138373742110, 134138403233760, 134138405298174, 134139447483934, 134139476975584, 134139479039999, 134139881717760, 134139908561305, 134139984354846, 134140009619359, 134140013846496, 134140015517689, 134140015812606, 134140015910911, 134140412272639, 136270346557849, 136270449721279, 136339573948416, 136779165964697, 136779271231897, 137805367869440, 137805457347925, 137805466293589, 137805491557717, 137805495762944, 137805499979093, 137805502076245, 137952065740253, 138021024177694, 138021053652510, 138365861101568, 138365887938560, 138365950580053, 138365959525717, 138365963738654, 138365984792415, 138365989002782, 138365993213791, 138365995310943, 138434875857305, 138434981126047, 138492694749141, 138503432167391, 138503836925952, 138503863769497, 138503926404437, 138503935352285, 138503939563038, 138503960616799, 138503964827551, 138503969038303, 138527056584693, 138537794002943, 138538330873855, 138538465099776, 138538466672640, 138538467188736, 138538482991104, 138538483515392, 138538490265600, 138538491936768, 138538492354560, 138538496679936, 138538498646016, 138538509836288, 138538511228928, 138538533519360, 138538553180160, 138538554572800, 138538555269120, 138538563518464, 138538565763072, 138538567729152, 138538567852032, 138538572472320, 138538574143488, 138538588782592, 138538592993280, 138538597220352, 138538597736448, 138538598612992, 138538598793216, 138538598858752, 138538598891520, 138538599170048, 138538599186432, 138538599268352]
set_option maxRecDepth 4096 in
private def dictionary_24 : Array Nat := #[138538599284736, 138538599309312, 138538599309313, 138538599309318, 138538599309343, 138538599309793, 138538599310950, 138538599312042, 138538599313408, 138538599314773, 138538599315456, 138538599315865, 138538599317022, 138538599317472, 138538599317503, 138539673051137, 138539941486593, 138540612575233, 138545041760262, 138545444413446, 138546921332743, 138550007816202, 138555779178496, 138555779182608, 138556720799761, 138556852920320, 138556852920337, 138561282113536, 138561283506197, 138561284202496, 138561284202517, 138561328242709, 138561416323072, 138561416323093, 138561416328533, 138564234903552, 138564236482584, 138564369113088, 138564369119232, 138564369119256, 138565847605273, 138565979725849, 138570679443486, 138570811564032, 138570811564062, 138572021620767, 138572153741343, 138572690620416, 138572692013077, 138572692291609, 138572692586526, 138572692709376, 138572692709407, 138572692715551, 138572692717567, 138572717875231, 138572724167167, 138572736752319, 138572780789791, 138572793372703, 138572799665791, 138572824829952, 138572824829983, 138572824838143, 138642081177696, 138675778216063, 138685165070472, 138711069089952, 138744501887167, 138813477216256, 138813477220608, 138813477222400, 138813477222656, 138814550958080, 138814550958337, 138831596617728, 138831614513425, 138831615488273, 138831623459089, 138831623461273, 138831686095121, 138831699251216, 138831716094225, 138831728742656, 138831729856785, 138831730827264, 138831730831360, 138831730831376, 138831730831616, 138831730831633, 138831730832725, 138831730833408, 138831730833681, 138831730833817, 138831730835455, 138836187279637, 138836294234389, 138840186552320, 138840188131352, 138840204974361, 138840213395737, 138840320317721, 138840320761856, 138840320766225, 138840320768024, 138840320768281, 138847587397919, 138847587399967, 138883404660736, 138883425714497, 138883538870272, 138883538870593, 138883538875733, 138900718743889, 138904913043797, 138905013707093, 138950781960192, 138950807132544, 138950916169728, 138950916175872, 138950916176256, 138952526782849, 138969035571200, 138969061857681, 138969062414737, 138969169780736, 138969169785105, 138969169787264]
set_option maxRecDepth 4096 in
private def dictionary_25 : Array Nat := #[138969169787281, 138976685973504, 138976685980056, 138977652316569, 138977759715328, 138977759721881, 138978162376704, 138978163955736, 138978189220249, 138978189638041, 138978195536281, 138978251854097, 138978260523417, 138978260801945, 138978265012248, 138978289883545, 138978290276761, 138978294503808, 138978296175001, 138978296586240, 138978296590609, 138978296592408, 138978296592768, 138978296592793, 138978296594431, 138985007480832, 138985009569823, 138985034324377, 138985034742175, 138985141696927, 138985141698559, 139053995384832, 139053995385312, 139055337562593, 139055874441216, 139055906021857, 139056008650752, 139056008651233, 139056008658943, 139062348866023, 139081778461177, 139088086695936, 139088088785407, 139088120242687, 139088120248831, 139088220905983, 139088220913663, 139099092541440, 139099092544010, 139124996563490, 139156843913791, 139260153815040, 139260153817760, 139271428112384, 139271472851626, 139271562321920, 139271562324650, 139271562330111, 139294245126144, 139294247217855, 139294291258047, 139294379338431, 139294379343871, 139564586473881, 139564693846971, 139569185946559, 139616501885931, 139637909613567, 139638110937088, 139638110942208, 139659451564032, 139659519988756, 139659585773568, 139659585778708, 139660896498709, 139660927955989, 139668175708160, 139668175715356, 139672271451167, 139711393817668, 139729622262869, 139729647428693, 139931242455040, 139931242460433, 139935403212800, 139935488480533, 139935537422336, 139935537426705, 139935537427476, 139935537427733, 139981574111232, 139981662197056, 139981708320768, 139981708326208, 139983050503489, 139987343893829, 139987345466693, 139999827722240, 139999916922193, 139999961931776, 139999961936145, 139999961937216, 139999961937233, 140003183157248, 140003183162708, 140004256899072, 140004256904533, 140004391124992, 140004391130453, 140004392701968, 140004393213952, 140004393213973, 140004393219413, 140004409020689, 140004416295168, 140004417961984, 140004417966353, 140004422705473, 140004435861504, 140004459549716, 140004479210816, 140004480598016, 140004480603477, 140004481127765, 140004481299797, 140004488992085, 140004489549141, 140004489688405]
set_option maxRecDepth 4096 in
private def dictionary_26 : Array Nat := #[140004491130197, 140004491785557, 140004491793408, 140004493754368, 140004493759508, 140004498498628, 140004514157909, 140004514813269, 140004514854229, 140004516394325, 140004516951381, 140004519023893, 140004523234645, 140004523245568, 140004523251008, 140004524643669, 140004524815701, 140004524922193, 140004525200725, 140004525217108, 140004525299029, 140004525334528, 140004525334549, 140004525334849, 140004525335620, 140004525338640, 140004525338880, 140004525338897, 140004525339648, 140004525339668, 140004525339925, 140004525339968, 140004525339985, 140004525339988, 140004525339989, 140004525339999, 140004525340149, 140004525340535, 140004525342037, 140004525342173, 140004525342559, 140004525342709, 140004525342719, 140006807041367, 140012981059584, 140012982638616, 140013070538069, 140013071064413, 140013115269120, 140013115274581, 140013115275288, 140013115276637, 140015218718047, 140015262758239, 140015799631872, 140015801720863, 140015889110357, 140015889806687, 140015933846879, 140015933849599, 140039019296117, 140081995815321, 140082103188893, 140119147274240, 140119147281856, 140141830078464, 140141855250816, 140141919556949, 140141927947733, 140141964288000, 140141964293461, 140141964294528, 140141964295637, 140146420324761, 140146527698393, 140150554230237, 140150956883968, 140150983727513, 140151046362453, 140151055310301, 140151091093504, 140151091098965, 140151091100057, 140151091101149, 140153337150943, 140176324031989, 140176995120629, 140187698984447, 140187732541440, 140187833212416, 140187866750976, 140187866757120, 140187866758656, 140194309201920, 140194309203462, 140209341587456, 140209341595156, 140213636554752, 140213636562456, 140219944796160, 140219946375192, 140219971639320, 140220034274324, 140220047433246, 140220047556126, 140220053749278, 140220068404766, 140220068486686, 140220072599070, 140220072697374, 140220076924416, 140220078890526, 140220079005696, 140220079010836, 140220079011840, 140220079011864, 140220079013376, 140220079013406, 140220079013887, 140221389733407, 140221421190687, 140221958062080, 140221960151071, 140222060699166, 140222060822047, 140222092279327, 140222092279807, 140290945966080]
set_option maxRecDepth 4096 in
private def dictionary_27 : Array Nat := #[140290945967712, 140297656860672, 140297764234854, 140297791070208, 140297791071846, 140297791078399, 140299374945895, 140323560881790, 140325037277184, 140325039367807, 140325146322559, 140325146328703, 140325171488383, 140325171494911, 140392548794046, 140393869999807, 140435766896358, 140444356833006, 140462593664767, 140462593666815, 140480998268928, 140480998276881, 140495896444928, 140495898023960, 140495914340625, 140495914866969, 140495923288345, 140495999082014, 140496015925023, 140496030654464, 140496030658833, 140496030660889, 140496030662174, 140496030662431, 140531464134656, 140531464142656, 140554146938880, 140554236417365, 140554247609856, 140554269974357, 140554281148416, 140554281153877, 140554281156096, 140554281156437, 140556428638039, 140558307680256, 140558307688281, 140562871091037, 140563644816926, 140563676389376, 140563676397406, 140564718558750, 140564750131200, 140564750139231, 140564884357120, 140564911200537, 140564973835605, 140564982783325, 140564986994206, 140565008047967, 140565008088927, 140565012258591, 140565016469343, 140565016485696, 140565017878357, 140565018451806, 140565018533727, 140565018566656, 140565018572117, 140565018573081, 140565018574173, 140565018574366, 140565018574623, 140565018574656, 140565018574677, 140565018574686, 140565018574687, 140565018574847, 140565679177567, 140588640892789, 140590788378624, 140590877857109, 140590895752806, 140590913648503, 140590922588160, 140590922589798, 140590922593621, 140590922594167, 140590922596351, 140599512530815, 140600041011071, 140600183611392, 140600183619456, 140622732189696, 140622732197781, 140627456661913, 140627564035993, 140632364293662, 140632395866112, 140632395874206, 140633438035486, 140633469607936, 140633469616031, 140633872269312, 140633899112857, 140633974906398, 140634000170911, 140634006478848, 140634006485401, 140634006486558, 140634006486943, 140634402848671, 140691720110037, 140702457528287, 140702994399199, 140703128616960, 140703130714080, 140703155460480, 140703218095424, 140703231254016, 140703260737536, 140703260745696, 140703262138336, 140703262318560, 140703262415232, 140703262416864, 140703262711296, 140703262711776]
set_option maxRecDepth 4096 in
private def dictionary_28 : Array Nat := #[140703262826496, 140703262831936, 140703262832640, 140703262833024, 140703262834176, 140703262834656, 140703262834687, 140704605011937, 140705276100577, 140710107938790, 140711584333824, 140711716972519, 140711716978663, 140711718545383, 140711718551551, 140714671341546, 140720307433455, 140721382227968, 140721400123665, 140721409071505, 140721514356704, 140721515470833, 140721516437504, 140721516441873, 140721516445664, 140721516445681, 140724735582176, 140724737662976, 140724737671156, 140725809324000, 140725811404800, 140725811412981, 140725945630720, 140725972474257, 140726035109205, 140726044057045, 140726048267796, 140726069321557, 140726077751296, 140726077759456, 140726079149397, 140726079152117, 140726079430641, 140726079709173, 140726079725556, 140726079807477, 140726079840256, 140726079845717, 140726079846801, 140726079847893, 140726079847956, 140726079848277, 140726079848416, 140726079848433, 140726079848436, 140726079848437, 140726079848447, 140728361549815, 140728897894391, 140729030549472, 140729032630272, 140729032638456, 140729990584601, 140730104291296, 140730106372096, 140730106380281, 140730509033472, 140730535877017, 140730641162208, 140730642831769, 140730642833401, 140730643243008, 140730643249561, 140730643251168, 140730643251193, 140734669783037, 140735206653949, 140735340871680, 140735443508766, 140735473000416, 140735474966046, 140735474966526, 140735475081216, 140735475088926, 140735475089376, 140735475089406, 140736414613504, 140736517250590, 140736546742240, 140736548823040, 140736548831231, 140736683048960, 140736772527445, 140736785686046, 140736806739807, 140736815169536, 140736815177696, 140736816570357, 140736817143806, 140736817225727, 140736817258496, 140736817263957, 140736817266206, 140736817266527, 140736817266656, 140736817266677, 140736817266686, 140736817266687, 140736951484416, 140736978327961, 140737085702143, 140737354137600, 140737354137631, 140737354138081, 140737354139238, 140737354140330, 140737354141696, 140737354143061, 140737354143744, 140737354144153, 140737354145310, 140737354145760, 140737354145791, 140737354260481, 140737354555398, 140737354833930, 140737355186176, 140737355190288]
set_option maxRecDepth 4096 in
private def dictionary_29 : Array Nat := #[140737355530261, 140737355710464, 140737355716608, 140737355716632, 140737355808793, 140737356103710, 140737356226560, 140737356226591, 140737356234751, 140737360453728, 140737363085448, 140737364664480, 140737370914816, 140737370919168, 140737370921216, 140737372028928, 140737372033297, 140737372553216, 140737372559641, 140737375191361, 140737379303424, 140737379309568, 140737379309952, 140737379402113, 140737380424081, 140737380876288, 140737380882840, 140737380948377, 140737380974592, 140737380978961, 140737380980760, 140737380981017, 140737380981120, 140737380981137, 140737380981145, 140737380982783, 140737381398943, 140737381400575, 140737385594880, 140737385595360, 140737385717760, 140737385718241, 140737385725951, 140737387297273, 140737387684351, 140737387692031, 140737388349962, 140737389928994, 140737398177792, 140737398180512, 140737398874112, 140737398876842, 140737398882303, 140737400269503, 140737400274943, 140737416772539, 140737419930603, 140737421246464, 140737421251584, 140737422557184, 140737422562324, 140737423088668, 140737425720388, 140737439405333, 140737442217984, 140737442223424, 140737443337553, 140737443534164, 140737443610624, 140737443614993, 140737443615764, 140737443616064, 140737443616085, 140737443618815, 140737444142429, 140737444312415, 140737444315135, 140737448353181, 140737450606592, 140737450614208, 140737452006869, 140737452285401, 140737452556288, 140737452561749, 140737452562841, 140737452563933, 140737454142965, 140737454800896, 140737454807040, 140737454808576, 140737455195654, 140737456119316, 140737456373760, 140737456381464, 140737456766976, 140737456772116, 140737456773144, 140737456774656, 140737456774686, 140737456775167, 140737456897567, 140737456898047, 140737461092352, 140737461093984, 140737461510144, 140737461511782, 140737461518335, 140737463090814, 140737463182975, 140737463189503, 140737467301566, 140737469933286, 140737470459630, 140737473617695, 140737475772416, 140737475780416, 140737477173077, 140737477746526, 140737477820416, 140737477825877, 140737477828126, 140737477828447, 140737479407479, 140737479966720, 140737479974784, 140737481645977, 140737481940894, 140737482031104]
set_option maxRecDepth 4096 in
private def dictionary_30 : Array Nat := #[140737482037657, 140737482038814, 140737482039199, 140737486249951, 140737486258176, 140737486263616, 140737486264320, 140737486264704, 140737486265856, 140737486266336, 140737486266367, 140737486389217, 140737486684134, 140737486776295, 140737486782463, 140737486962666, 140737487380465, 140737487577076, 140737487650816, 140737487656277, 140737487658976, 140737487658997, 140737487831040, 140737487839224, 140737487904761, 140737487929344, 140737487935897, 140737487937504, 140737487937529, 140737488216061, 140737488224256, 140737488231966, 140737488232416, 140737488232446, 140737488314367, 140737488330751, 140737488347136, 140737488347167, 140737488347617, 140737488348774, 140737488349183, 140737488349866, 140737488351505, 140737488352276, 140737488352576, 140737488352597, 140737488353304, 140737488353561, 140737488353664, 140737488353689, 140737488354781, 140737488354816, 140737488354846, 140737488355167, 140737488355231, 140737488355296, 140737488355317, 140737488355321, 140737488355326]
def dictionary : Array (Array Nat) := #[dictionary_0, dictionary_1, dictionary_2, dictionary_3, dictionary_4, dictionary_5, dictionary_6, dictionary_7, dictionary_8, dictionary_9, dictionary_10, dictionary_11, dictionary_12, dictionary_13, dictionary_14, dictionary_15, dictionary_16, dictionary_17, dictionary_18, dictionary_19, dictionary_20, dictionary_21, dictionary_22, dictionary_23, dictionary_24, dictionary_25, dictionary_26, dictionary_27, dictionary_28, dictionary_29, dictionary_30]
private def nodeHeaders_0 : Array Nat := #[0, 1, 0, 2, 4, 8, 10, 20, 24, 26, 30, 32, 34, 38, 40, 42, 64, 66, 70, 72, 84, 86, 88, 90, 92, 96, 98, 100, 118, 120, 122, 124, 128, 136, 138, 140, 156, 160, 168, 170, 176, 182, 184, 186, 192, 194, 256, 258, 260, 262, 266, 268, 270, 272, 274, 278, 292, 294, 298, 300, 310, 314, 316, 320, 322, 324, 326, 328, 332, 338, 340, 344, 346, 348, 350, 352, 354, 362, 372, 374, 376, 380, 382, 388, 390, 392, 394, 396, 398, 490, 492, 494, 496, 498, 502, 504, 508, 510, 514, 518, 520, 524, 528, 530, 532, 534, 538, 542, 576, 578, 580, 582, 584, 586, 588, 590, 596, 610, 618, 632, 654, 658, 660, 662, 838, 846, 848, 862]
private def nodeHeaders_1 : Array Nat := #[864, 872, 874, 878, 880, 882, 942, 946, 948, 952, 954, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 980, 984, 988, 992, 994, 996, 998, 1000, 1002, 1008, 1012, 1014, 1016, 1018, 1022, 1024, 1026, 1028, 1032, 1036, 1042, 1046, 1048, 1050, 1056, 1060, 1072, 1074, 1078, 1080, 1082, 1112, 1114, 1122, 1124, 1136, 1140, 1156, 1168, 1242, 1248, 1254, 1258, 1260, 1280, 1324, 1328, 1332, 1340, 1342, 1418, 1422, 1428, 1432, 1436, 1442, 1456, 1462, 1468, 1472, 1478, 1492, 1506, 1510, 1514, 1516, 1518, 1522, 1526, 1534, 1538, 1540, 1546, 1556, 1564, 1566, 1570, 1576, 1584, 1598, 1600, 1610, 1614, 1632, 1634, 1638, 1642, 1644, 1648, 1650, 1652, 1658, 1662, 1666, 1668, 1720, 1722, 1726, 1730, 1732, 1790, 1794, 1796, 1798, 1824, 1828, 1832]
private def nodeHeaders_2 : Array Nat := #[1836, 1842, 1854, 1858, 1864, 1870, 1872, 1968, 1972, 1978, 1984, 1992, 1994, 2000, 2002, 2006, 2010, 2012, 2022, 2026, 2030, 2036, 2042, 2050, 2052, 2056, 2060, 2087, 2088, 2090, 2092, 2150, 2156, 2158, 2180, 2184, 2190, 2194, 2196, 2198, 2200, 2206, 2210, 2278, 2285, 2288, 2290, 2300, 2302, 2306, 2308, 2310, 2316, 2320, 2328, 2332, 2338, 2340, 2342, 2344, 2348, 2350, 2352, 2356, 2358, 2360, 2362, 2368, 2372, 2374, 2378, 2380, 2382, 2384, 2392, 2394, 2906, 2908, 2910, 2920, 2922, 2924, 2926, 2930, 2932, 2936, 2938, 2944, 2946, 2950, 2952, 2970, 2974, 2978, 2982, 2984, 2988, 3014, 3018, 3026, 3032, 3052, 3054, 3056, 3080, 3082, 3086, 3088, 3116, 3150, 3154, 3158, 3162, 3168, 3210, 3216, 3218, 3222, 3226, 3228, 3232, 3236, 3240, 3244, 3248, 3256, 3264, 3272]
private def nodeHeaders_3 : Array Nat := #[3274, 3276, 3278, 3284, 3292, 3304, 3306, 3310, 3314, 3318, 3324, 3330, 3332, 3338, 3354, 3356, 3358, 3362, 3366, 3404, 3408, 3410, 3416, 3426, 3430, 3436, 3438, 3440, 3442, 3454, 3458, 3464, 3466, 3468, 3484, 3486, 3568, 3570, 3578, 3580, 3586, 3594, 3596, 3598, 3706, 3708, 3710, 3718, 3724, 3726, 3734, 3750, 3752, 3754, 3758, 3764, 3766, 3770, 3774, 3776, 3780, 3782, 3786, 3792, 3796, 3806, 3808, 3814, 3820, 3822, 3826, 3828, 3830, 3836, 3838, 3848, 3850, 4070, 4074, 4076, 4078, 4086, 4088, 4096, 4100, 4103, 4104, 4106, 4108, 4110, 4112, 4116, 4120, 4146, 4148, 4152, 4154, 4158, 4166, 4168, 4172, 4176, 4178, 4182, 4186, 4190, 4192, 4214, 4216, 4224, 4228, 4234, 4240, 4244, 4248, 4254, 4256, 4266, 4284, 4310, 4322, 4356, 4414, 4420, 4430, 4436, 4438, 4490]
private def nodeHeaders_4 : Array Nat := #[4494, 4496, 4498, 4502, 4504, 4510, 4512, 4514, 4518, 4522, 4528, 4530, 4532, 4537, 4538, 4540, 4542, 4544, 4546, 4550, 4552, 4554, 4556, 4560, 4562, 4566, 4570, 4598, 4600, 4602, 4604, 4606, 4618, 4620, 4624, 4626, 4628, 4630, 4634, 4640, 4646, 4648, 4650, 4652, 4654, 4656, 4660, 4666, 4670, 4672, 4676, 4688, 4700, 4712, 4776, 4780, 4790, 4800, 4804, 4814, 4826, 4836, 4844, 4846, 4886, 4892, 4902, 4904, 4936, 4940, 4946, 4966, 5000, 5007, 5022, 5042, 5052, 5056, 5058, 5060, 5062, 5074, 5078, 5082, 5084, 5086, 5088, 5092, 5100, 5308, 5322, 5332, 5344, 5348, 5352, 5354, 5362, 5364, 5366, 5368, 5410, 5412, 5414, 5418, 5420, 5424, 5426, 5428, 5430, 5432, 5434, 5438, 5442, 5444, 5446, 5450, 5452, 5454, 5456, 5458, 5462, 5464, 5466, 5470, 5474, 5476, 5478, 5480]
private def nodeHeaders_5 : Array Nat := #[5482, 5484, 5486, 5490, 5492, 5496, 5500, 5504, 5506, 5508, 5512, 5520, 5524, 5526, 5528, 5530, 5532, 5562, 5572, 5576, 5578, 5586, 5590, 5592, 5594, 5618, 5620, 5622, 5628, 5632, 5636, 5648, 5654, 5658, 5662, 5672, 5680, 5686, 5688, 5690, 5692, 5698, 5710, 5712, 5722, 5724, 5726, 5728, 5730, 5732, 5738, 5740, 5744, 5746, 5752, 5756, 5772, 5778, 5780, 5786, 5788, 5790, 5792, 5798, 5808, 5810, 5814, 5826, 5828, 5834, 5836, 5840, 5846, 5848, 5850, 5854, 5872, 5874, 5876, 5882, 5886, 5896, 5900, 5902, 5904, 5906, 5912, 5916, 5922, 5932, 5940, 5942, 5946, 5948, 5954, 5958, 5962, 5968, 5970, 5982, 5984, 5992, 5994, 6006, 6012, 6014, 6018, 6022, 6024, 6026, 6032, 6036, 6038, 6040, 6042, 6044, 6046, 6048, 6054, 6056, 6058, 6062, 6066, 6088, 6094, 6100, 6110, 6112]
private def nodeHeaders_6 : Array Nat := #[6116, 6122, 6126, 6130, 6136, 6142, 6158, 6168, 6172, 6178, 6196, 6210, 6212, 6216, 6218, 6230, 6234, 6250, 6258, 6262, 6264, 6270, 6276, 6280, 6282, 6286, 6290, 6292, 6310, 6312, 6320, 6324, 6328, 6330, 6332, 6336, 6340, 6342, 6344, 6348, 6350, 6354, 6358, 6362, 6366, 6374, 6384, 6388, 6412, 6438, 6484, 6494, 6496, 6498, 6506, 6510, 6512, 6516, 6520, 6524, 6528, 6548, 6588, 6652, 6656, 6661, 6682, 6698, 6726, 6744, 6752, 6778, 6804, 6810, 6976, 6988, 6992, 6996, 7002, 7006, 7010, 7018, 7026, 7030, 7036, 7041, 7050, 7068, 7092, 7142, 7146, 7150, 7152, 7154, 7162, 7170, 7177, 7188, 7206, 7232, 7236, 7296, 7303, 7304, 7306, 7310, 7319, 7320, 7322, 7326, 7334, 7342, 7354, 7359, 7362, 7364, 7372, 7377, 7466, 7600, 7800, 7804, 7808, 7810, 7812, 7816, 7820, 8100]
private def nodeHeaders_7 : Array Nat := #[8108, 8112, 8122, 8130, 8138, 8146, 8152, 8156, 8160, 8166, 8170, 8176, 8188, 8196, 8208, 8216, 8220, 8226, 8276, 8284, 8294, 8306, 8310, 8314, 8318, 8328, 8336, 8340, 8350, 8358, 8369, 8388, 8410, 8452, 8512, 8516, 8520, 8524, 8534, 8542, 8546, 8556, 8570, 8574, 8602, 8610, 8612, 8616, 8620, 8626, 8632, 8638, 8648, 8662, 8686, 8692, 8694, 8698, 8700, 8704, 8706, 8724, 8728, 8730, 8734, 8740, 8746, 8756, 8760, 8764, 8766, 8770, 8774, 8778, 8790, 8794, 8796, 8808, 8814, 8826, 8830, 8834, 8840, 8844, 8850, 8862, 8866, 8870, 8878, 8892, 8898, 8928, 8936, 8938, 8946, 8954, 8956, 8964, 8968, 8976, 8978, 8984, 8992, 8998, 9002, 9004, 9014, 9022, 9026, 9035, 9054, 9096, 9128, 9130, 9132, 9176, 9180, 9184, 9194, 9196, 9206, 9210, 9218, 9220, 9231, 9250, 9292, 9312]
private def nodeHeaders_8 : Array Nat := #[9370, 9386, 9394, 9402, 9410, 9418, 9422, 9428, 9432, 9450, 9456, 9464, 9474, 9485, 9486, 9488, 9536, 9558, 9580, 9586, 9588, 9594, 9598, 9676, 9682, 9694, 9704, 9716, 9718, 9724, 9726, 9728, 9732, 9738, 9752, 9756, 9762, 9768, 9772, 9786, 9790, 9794, 9798, 9802, 9816, 9818, 9824, 9826, 9830, 9834, 9836, 9842, 9852, 9858, 9862, 9864, 9866, 9870, 9876, 9878, 9882, 9886, 9894, 9906, 9918, 9932, 9936, 9956, 10004, 10008, 10084, 10088, 10090, 10092, 10096, 10098, 10100, 10104, 10106, 10108, 10116, 10134, 10138, 10140, 10142, 10150, 10168, 10174, 10178, 10182, 10192, 10196, 10212, 10216, 10222, 10224, 10236, 10256, 10262, 10266, 10270, 10280, 10282, 10288, 10340, 10466, 10468, 10474, 10476, 10488, 10494, 10500, 10514, 10516, 10522, 10544, 10552, 10556, 10558, 10562, 10808, 10812, 10814, 10820, 10826, 10828, 10832, 10838]
private def nodeHeaders_9 : Array Nat := #[10846, 10862, 10868, 10870, 10880, 10892, 10898, 10906, 10916, 10930, 10938, 10942, 10950, 10960, 10970, 10974, 10984, 10994, 11008, 11020, 11036, 11048, 11066, 11070, 11086, 11122, 11180, 11186, 11194, 11200, 11214, 11222, 11234, 11238, 11242, 11248, 11254, 11256, 11258, 11260, 11264, 11274, 11296, 11328, 11334, 11342, 11346, 11352, 11356, 11362, 11368, 11378, 11386, 11392, 11400, 11412, 11424, 11442, 11476, 11480, 11484, 11488, 11500, 11504, 11506, 11508, 11516, 11520, 11524, 11528, 11532, 11538, 11543, 11546, 12106, 12110, 12114, 12119, 12130, 12154, 12174, 12178, 12190, 12194, 12200, 12204, 12228, 12242, 12244, 12260, 12274, 12278, 12280, 13190, 13196, 13202, 13216, 13242, 13250, 13254, 13262, 13264, 13270, 13288, 13290, 13322, 13328, 13332, 13346, 13356, 13362, 13366, 13388, 13410, 13414, 13420, 13426, 13434, 13440, 13442, 13448, 13460, 13480, 13488, 13500, 13504, 13510, 13512]
private def nodeHeaders_10 : Array Nat := #[13530, 13532, 13534, 13570, 13572, 13576, 13578, 13580, 15188, 15200, 15206, 15218, 15224, 15238, 15250, 15270, 15294, 15300, 15362, 15372, 15374, 15376, 15380, 15386, 15392, 15406, 15410, 15416, 15422, 15436, 15440, 15442, 15444, 15448, 15452, 15470, 15498, 15504, 15560, 15572, 15580, 15600, 15608, 15618, 15624, 15626, 15628, 15630, 15632, 15634, 15644, 15646, 15652, 15654, 15658, 15668, 15672, 15674, 15676, 15678, 15684, 15688, 15698, 15704, 15714, 15716, 15718, 15720, 15722, 15730, 15732, 15734, 15736, 15740, 15744, 15754, 15756, 15758, 15760, 15762, 15764, 15768, 15770, 15774, 15780, 15788, 15800, 15826, 15834, 15838, 15842, 15846, 15852, 15856, 15862, 15880, 15906, 15910, 15916, 15946, 15952, 16004, 16010, 16014, 16022, 16086, 16090, 16092, 16098, 16106, 16114, 16126, 16134, 16136, 16142, 16144, 16146, 16150, 16160, 16166, 16170, 16176, 16178, 16182, 16202, 16210, 16214, 16218]
private def nodeHeaders_11 : Array Nat := #[16224, 16230, 16236, 16242, 16252, 16262, 16264, 16268, 16270, 16288, 16296, 16298, 16302, 16320, 16324, 16326, 16366, 16368, 16374, 16376, 16378, 16472, 16476, 16480, 16482, 16484, 16488, 16496, 16498, 16504, 16506, 17594, 17598, 17602, 17608, 17624, 17628, 17630, 17636, 17638, 17640, 17644, 17646, 17648, 17650, 17652, 17666, 17674, 17678, 17682, 17686, 17688, 17690, 17692, 17694, 17696, 17700, 17702, 17704, 17710, 17712, 17716, 17718, 17720, 17728, 17734, 17738, 17746, 17762, 17778, 17782, 17786, 17796, 17798, 17802, 17804, 17810, 17820, 17834, 17838, 17842, 17846, 17848, 17852, 17854, 17876, 17908, 17954, 17958, 17962, 17982, 17988, 17998, 18006, 18008, 18010, 18014, 18020, 18024, 18028, 18030, 18032, 18034, 18036, 18038, 18040, 18042, 18044, 18048, 18050, 18052, 18056, 18058, 18060, 18064, 18066, 18074, 18080, 18082, 18096, 18100, 18104, 18108, 18112, 18116, 18128, 18134, 18136]
private def nodeHeaders_12 : Array Nat := #[18138, 18140, 18144, 18146, 18150, 18154, 18156, 18158, 18172, 18174, 18178, 18184, 18190, 18196, 18198, 18202, 18220, 18224, 18244, 18248, 18252, 18256, 18260, 18270, 18276, 18284, 18286, 18290, 18304, 18318, 18322, 18328, 18333, 18344, 18364, 18444, 18450, 18456, 18466, 18468, 18470, 18476, 18480, 18490, 18492, 18556, 18560, 18562, 18564, 18572, 18574, 18580, 18584, 18596, 18616, 18620, 18626, 18634, 18650, 18658, 18660, 18672, 18690, 18730, 18734, 18746, 18752, 18766, 18770, 18772, 18806, 18810, 18816, 18818, 18820, 18822, 18880, 18882, 18888, 18890, 18900, 18902, 18904, 18906, 18910, 18916, 19076, 19086, 19090, 19092, 19094, 19100, 19110, 19112, 19116, 19118, 19120, 19124, 19128, 19130, 19132, 19134, 19136, 19138, 19140, 19144, 19148, 19152, 19162, 19164, 19172, 19188, 19190, 19204, 19206, 19214, 19220, 19222, 19230, 19784, 19786, 19788, 19790, 19796, 19812, 19820, 19826, 19838]
private def nodeHeaders_13 : Array Nat := #[19842, 19844, 19846, 19848, 19862, 19868, 19874, 19886, 19890, 19893, 19896, 19898, 19900, 19902, 19904, 19906, 19908, 19910, 19926, 19932, 19936, 19938, 19940, 19946, 19958, 19970, 19974, 19982, 19984, 19988, 19990, 20000, 20008, 20012, 20020, 20024, 20034, 20046, 20050, 20052, 20056, 20068, 20072, 20074, 20076, 20078, 20080, 20082, 20084, 20086, 20088, 20094, 20114, 20132, 20156, 20208, 20218, 20256, 20260, 20262, 20266, 20268, 20272, 20277, 20292, 20302, 20332, 20350, 20354, 20362, 20388, 20390, 20392, 20394, 20434, 20446, 20450, 20454, 20456, 20458, 20466, 20476, 20478, 20490, 20494, 20496, 20498, 20500, 20502, 20506, 20508, 20510, 20514, 20528, 20530, 20532, 20538, 20542, 20546, 20550, 20558, 20562, 20568, 20570, 20572, 20574, 20588, 20594, 20596, 20606, 20624, 20648, 20710, 20712, 20714, 20716, 20718, 20724, 20726, 20732, 20734, 20784, 20786, 20788, 20790, 20792, 20794, 20798]
private def nodeHeaders_14 : Array Nat := #[20802, 20804, 20806, 20810, 20826, 20828, 20830, 20846, 20852, 20854, 20860, 20862, 20864, 20866, 20870, 20876, 20886, 20894, 20898, 20902, 20904, 20908, 20910, 20912, 20916, 20918, 20922, 20934, 20942, 20950, 20952, 20965, 20978, 20996, 21012, 21054, 21062, 21070, 21078, 21084, 21094, 21138, 21154, 21172, 21238, 21242, 21246, 21250, 21264, 21280, 21286, 21290, 21310, 21314, 21324, 21398, 21406, 21408, 21434, 21436, 21438, 21440, 21444, 21446, 21454, 21458, 21460, 21466, 21468, 21470, 21472, 21474, 21478, 21480, 21482, 21484, 21488, 21492, 21494, 21496, 21502, 21506, 21510, 21512, 21514, 21524, 21532, 21534, 21538, 21540, 21544, 21546, 21548, 21550, 21554, 21558, 21560, 21564, 21570, 21576, 21580, 21582, 21586, 21588, 21592, 21594, 21598, 21612, 21620, 21622, 21626, 21628, 21636, 21640, 21656, 21676, 21730, 21740, 21776, 21778, 21782, 21784, 21786, 21802, 21814, 21822, 21828, 21830]
private def nodeHeaders_15 : Array Nat := #[21832, 21834, 21838, 21842, 21848, 21858, 21860, 21870, 21872, 21880, 21892, 21896, 21898, 21902, 21904, 21910, 21912, 21916, 21918, 21924, 21926, 21934, 21938, 21944, 21948, 21952, 21956, 21964, 21968, 21970, 21976, 21978, 21980, 21982, 21984, 21988, 21992, 21994, 21996, 21998, 22002, 22004, 22010, 22012, 22014, 22024, 22030, 22040, 22042, 22052, 22056, 22060, 22062, 22068, 22070, 22072, 22076, 22078, 22082, 22084, 22086, 22088, 22090, 22100, 22104, 22106, 22110, 22112, 22116, 22120, 22122, 22124, 22136, 22146, 22148, 22152, 22154, 22156, 22160, 22162, 22164, 22166, 22168, 22176, 22190, 22204, 22222, 22262, 22292, 22296, 22302, 22306, 22308, 22310, 22314, 22316, 22318, 22320, 22324, 22326, 22328, 22330, 22332, 22340, 22344, 22354, 22360, 22362, 22364, 22368, 22372, 22376, 22378, 22380, 22386, 22392, 22396, 22398, 22403, 22416, 22430, 22448, 22480, 22498, 22500, 22514, 22520, 22522]
private def nodeHeaders_16 : Array Nat := #[22526, 22530, 22532, 22536, 22538, 22552, 22562, 22566, 22568, 22570, 22572, 22576, 22596, 22612, 22630, 22686, 22722, 22726, 22732, 22740, 22742, 22744, 22750, 22760, 22764, 22768, 22772, 22776, 22778, 22784, 22790, 22792, 22796, 22798, 22808, 22816, 22818, 22828, 22838, 22842, 22844, 22846, 22848, 22852, 22856, 22858, 22864, 22866, 22870, 22872, 22878, 22888, 22892, 22894, 22896, 22898, 22902, 22914, 22918, 22920, 22922, 22924, 22928, 22930, 22934, 22936, 22940, 22944, 22946, 22950, 22954, 22956, 22958, 22960, 22962, 22966, 22968, 22970, 22972, 22974, 22984, 22990, 22992, 22994, 22998, 23002, 23004, 23006, 23010, 23012, 23014, 23018, 23020, 23032, 23036, 23038, 23042, 23048, 23060, 23076, 23092, 23116, 23164, 23174, 23212, 23216, 23224, 23230, 23236, 23240, 23256, 23258, 23266, 23276, 23280, 23286, 23298, 23306, 23310, 23320, 23324, 23328, 23334, 23346, 23352, 23356, 23362, 23366]
private def nodeHeaders_17 : Array Nat := #[23378, 23384, 23388, 23394, 23398, 23400, 23402, 23407, 23412, 23416, 23418, 23420, 23422, 23427, 23432, 23436, 23438, 23440, 23442, 23446, 23458, 23462, 23468, 23472, 23476, 23488, 23494, 23500, 23504, 23506, 23514, 23518, 23524, 23528, 23534, 23540, 23542, 23554, 23566, 23578, 23618, 23678, 23680, 23682, 23690, 23692, 23698, 23700, 23742, 23750, 23756, 23768, 23772, 23776, 23778, 23782, 23784, 23786, 23788, 23792, 23800, 23806, 23816, 23820, 23828, 23830, 23836, 23842, 23844, 23852, 23864, 23874, 23880, 23882, 23886, 23890, 23892, 23894, 23898, 23902, 23904, 23908, 23912, 23922, 23930, 23932, 23938, 23944, 23950, 23958, 23978, 24006, 24046, 24068, 24074, 24080, 24086, 24088, 24094, 24100, 24102, 24108, 24114, 24120, 24126, 24132, 24139, 24214, 24328, 24464, 24658, 24666, 24670, 24676, 24678, 24683, 24698, 24706, 24724, 24746, 24838, 24844, 24846, 24852, 24854, 24860, 24862, 24868]
private def nodeHeaders_18 : Array Nat := #[24872, 24880, 24886, 24890, 24896, 24898, 24904, 24908, 24910, 24918, 24924, 24927, 24940, 24956, 24980, 25006, 25014, 25026, 25028, 25038, 25062, 25096, 25104, 25110, 25116, 25118, 25126, 25129, 25142, 25158, 25176, 25212, 25228, 25236, 25242, 25246, 25250, 25252, 25260, 25268, 25274, 25276, 25286, 25290, 25296, 25300, 25306, 25311, 25324, 25340, 25360, 25390, 25406, 25412, 25414, 25420, 25422, 25426, 25431, 25444, 25460, 25480, 25504, 25514, 25520, 25522, 25532, 25537, 25550, 25566, 25580, 25620, 25634, 25642, 25644, 25652, 25654, 25662, 25664, 25672, 25674, 25682, 25684, 25686, 25698, 25702, 25714, 25728, 25750, 25806, 25810, 25820, 25824, 25828, 25852, 25860, 25862, 25872, 25878, 25880, 25882, 25892, 25896, 25900, 25902, 25910, 25920, 25926, 25928, 25930, 25934, 25940, 25942, 25944, 25948, 25952, 25954, 25956, 25960, 25966, 25970, 25974, 25977, 25990, 26012, 26028, 26058, 26064]
private def nodeHeaders_19 : Array Nat := #[26068, 26076, 26084, 26088, 26092, 26094, 26098, 26100, 26108, 26112, 26118, 26120, 26122, 26132, 26136, 26140, 26142, 26150, 26156, 26162, 26170, 26172, 26178, 26182, 26184, 26186, 26194, 26196, 26204, 26218, 26234, 26250, 26276, 26330, 26332, 26338, 26344, 26348, 26368, 26378, 26380, 26384, 26389, 26408, 26422, 26440, 26442, 26458, 26460, 26462, 26466, 26491, 26492, 26494, 26496, 26498, 26502, 26507, 26512, 26514, 26518, 26521, 26522, 26524, 26526, 26528, 26534, 26536, 26538, 26548, 26552, 26554, 26556, 26558, 26565, 26570, 26572, 26576, 26578, 26582, 26592, 26596, 26600, 26602, 26604, 26608, 26613, 26618, 26622, 26624, 26626, 26630, 26640, 26646, 26658, 26670, 26686, 26708, 26758, 26764, 26768, 26778, 26782, 26786, 26794, 26800, 26802, 26808, 26812, 26814, 26818, 26826, 26832, 26834, 26836, 26842, 26860, 26876, 26894, 26912, 26992, 26998, 27000, 27008, 27016, 27020, 27030, 27038]
private def nodeHeaders_20 : Array Nat := #[27044, 27048, 27050, 27060, 27066, 27076, 27082, 27088, 27092, 27096, 27100, 27102, 27104, 27108, 27122, 27124, 27128, 27130, 27132, 27150, 27174, 27228, 27234, 27240, 27246, 27252, 27258, 27264, 27274, 27280, 27290, 27296, 27300, 27310, 27314, 27318, 27326, 27336, 27376, 27380, 27384, 27388, 27394, 27398, 27404, 27410, 27422, 27426, 27430, 27434, 27440, 27448, 27454, 27458, 27463, 27476, 27492, 27514, 27534, 27542, 27546, 27552, 27564, 27570, 27584, 27622, 27626, 27638, 27644, 27646, 27655, 27668, 27694, 27710, 27728, 27734, 27736, 27740, 27744, 27752, 27756, 27760, 27764, 27766, 27771, 27784, 27806, 27820, 27840, 27846, 27848, 27852, 27856, 27858, 27862, 27866, 27868, 27872, 27878, 27882, 27886, 27888, 27892, 27900, 27904, 27908, 27912, 27914, 27918, 27926, 27928, 27932, 27948, 27954, 27961, 28022, 28132, 28136, 28266, 28391, 28392, 28394, 28396, 28401, 28402, 28404, 28406, 28411]
private def nodeHeaders_21 : Array Nat := #[28412, 28416, 28418, 28422, 28427, 28428, 28430, 28432, 28437, 28438, 28440, 28442, 28447, 28466, 28480, 28496, 28515, 28516, 28518, 28520, 28525, 28526, 28528, 28530, 28535, 28536, 28538, 28540, 28546, 28551, 28570, 28584, 28600, 28621, 28622, 28624, 28628, 28633, 28638, 28640, 28644, 28648, 28652, 28654, 28659, 28678, 28694, 28710, 28729, 28734, 28736, 28738, 28742, 28747, 28766, 28782, 28800, 28818, 28822, 28826, 28830, 28842, 28846, 28856, 28876, 28886, 28896, 28902, 28906, 28910, 28914, 28918, 28926, 28930, 28949, 28968, 28982, 29004, 29009, 29014, 29016, 29020, 29024, 29026, 29032, 29036, 29040, 29044, 29050, 29054, 29058, 29068, 29072, 29086, 29092, 29096, 29104, 29108, 29112, 29119, 29474, 29478, 29482, 29485, 29494, 30130, 30134, 30138, 30144, 30154, 30158, 30170, 30174, 30186, 30190, 30196, 30897, 30912, 30926, 30942, 30946, 30950, 30968, 30986, 30994, 31006, 31020, 31022]
private def nodeHeaders_22 : Array Nat := #[31026, 31028, 31030, 31034, 31048, 31056, 31058, 31088, 31090, 31092, 31614, 31616, 31620, 31622, 31625, 31640, 31654, 31670, 31684, 31700, 31716, 31730, 31735, 31748, 31766, 31778, 31790, 31795, 31808, 31826, 31842, 31852, 31854, 31856, 31861, 31874, 31892, 31904, 31916, 31918, 31920, 31922, 31927, 31938, 31956, 31972, 31990, 31994, 32012, 32030, 32044, 32048, 32064, 32080, 32094, 32099, 32174, 32282, 32406, 32492, 32494, 32498, 32503, 32516, 32528, 32546, 32556, 32558, 32564, 32566, 32568, 32570, 32580, 32582, 32610, 32618, 32626, 32628, 32630, 32636, 32638, 32644, 32646, 32648, 32650, 32652, 32654, 32656, 32662, 32664, 32668, 32670, 32676, 32678, 32686, 32688, 32690, 32692, 32708, 32736, 32746, 32748, 32756, 32758, 32764, 32766, 32772, 32774, 32780, 32786, 32794, 32802, 32818, 32846, 32854, 32860, 32868, 32884, 32916, 32922, 32930, 32938, 32944, 32951, 32964, 32980, 32990, 33000]
private def nodeHeaders_23 : Array Nat := #[33004, 33009, 33022, 33034, 33049, 33060, 33078, 33098, 33102, 33118, 33134, 33150, 33162, 33166, 33171, 33246, 33358, 33437, 33454, 33474, 33486, 33491, 33504, 33520, 33530, 33534, 33538, 33542, 33558, 33562, 33564, 33584, 33592, 33596, 33598, 33602, 33604, 33608, 33610, 33612, 33616, 33622, 33626, 33643, 33656, 33670, 33675, 33686, 33712, 33730, 33734, 33738, 33753, 33828, 33912, 33916, 33918, 33922, 33936, 33939, 33956, 33970, 33974, 33987, 34004, 34014, 34016, 34196, 34200, 34208, 34210, 34212, 34490, 34494, 34502, 34510, 34512, 34514, 34522, 35458, 35460, 35464, 35467, 35482, 35496, 35514, 35530, 35550, 35552, 35556, 35560, 35562, 35564, 35566, 35570, 35588, 35608, 35624, 35644, 35646, 35658, 35664, 35674, 35678, 35682, 35696, 35700, 35702, 35710, 35720, 35722, 35724, 35726, 35730, 35736, 35742, 35744, 35748, 35750, 35756, 35762, 35766, 35770, 35774, 35776, 35780, 35784, 35788]
private def nodeHeaders_24 : Array Nat := #[35792, 35796, 35802, 35806, 35816, 35828, 35830, 35836, 35838, 35840, 35846, 35848, 35858, 35864, 35872, 35888, 35900, 35902, 35906, 35908, 35930, 35932, 35964, 36022, 36024, 36064, 36068, 36074, 36076, 36094, 36130, 36138, 36140, 36142, 36144, 36150, 36172, 36714, 36718, 36720, 36724, 36728, 36730, 36732, 36734, 36736, 36738, 36746, 36748, 36752, 36766, 36768, 36770, 36776, 36778, 36780, 36782, 36784, 36786, 36792, 36800, 36808, 36810, 36814, 36822, 36826, 36832, 36838, 36842, 36846, 36848, 36852, 36854, 36858, 36860, 36864, 36866, 36870, 36872, 36874, 36880, 36882, 36884, 36888, 36890, 36892, 36896, 36900, 36908, 36912, 36920, 36924, 36926, 36928, 36932, 36938, 36940, 36954, 36956, 36960, 36964, 36968, 36974, 36980, 36984, 36988, 36992, 36994, 36998, 37002, 37006, 37008, 37012, 37022, 37026, 37028, 37034, 37036, 37042, 37046, 37050, 37054, 37070, 37092, 37094, 37098, 37102, 37106]
private def nodeHeaders_25 : Array Nat := #[37112, 37116, 37128, 37132, 37138, 37168, 37174, 37180, 37212, 37214, 37218, 37220, 37224, 37264, 37268, 37272, 37274, 37278, 37280, 37282, 37288, 37292, 37294, 37312, 37314, 37328, 37362, 37456, 37458, 37460, 37462, 37466, 37468, 37472, 37482, 37486, 37492, 37494, 38204, 38212, 38214, 38216, 38220, 38222, 38224, 38226, 38230, 38236, 38238, 38240, 38244, 38246, 38249, 38250, 38252, 38254, 38256, 38258, 38260, 38262, 38264, 38270, 38272, 38278, 38280, 38282, 38284, 38287, 38300, 38314, 38330, 38344, 38366, 38380, 38384, 38386, 38388, 38405, 38408, 38410, 38412, 38414, 38418, 38420, 38424, 38427, 38450, 38464, 38476, 38478, 38482, 38504, 38506, 38508, 38522, 38524, 38526, 38528, 38530, 38544, 38548, 38552, 38556, 38560, 38566, 38570, 38586, 38598, 38616, 38636, 38642, 38644, 38660, 38672, 38674, 38676, 38678, 38682, 38688, 38692, 38699, 38710, 38726, 38740, 38752, 38772, 38786, 38790]
private def nodeHeaders_26 : Array Nat := #[38800, 38802, 38804, 38806, 38808, 38810, 38812, 38816, 38818, 38820, 38822, 38824, 38826, 38828, 38832, 38834, 38836, 38838, 38842, 38844, 38846, 38848, 38854, 38856, 38863, 38874, 38890, 38904, 38914, 38934, 38946, 38948, 38956, 38960, 38962, 38964, 38968, 38970, 38974, 38976, 38980, 38982, 38984, 38986, 38988, 38995, 39006, 39022, 39034, 39048, 39070, 39082, 39086, 39088, 39090, 39096, 39100, 39102, 39104, 39106, 39110, 39112, 39114, 39116, 39118, 39120, 39122, 39140, 39156, 39170, 39192, 39206, 39208, 39210, 39214, 39220, 39223, 39234, 39246, 39272, 39284, 39290, 39310, 39312, 39314, 39326, 39328, 39334, 39336, 39340, 39342, 39348, 39354, 39360, 39374, 39390, 39400, 39424, 39428, 39440, 39446, 39452, 39454, 39460, 39462, 39468, 39470, 39477, 39488, 39500, 39518, 39530, 39552, 39556, 39558, 39564, 39566, 39568, 39570, 39586, 39602, 39614, 39634, 39636, 39640, 39645, 39656, 39670]
private def nodeHeaders_27 : Array Nat := #[39686, 39698, 39715, 39726, 39740, 39752, 39776, 39799, 39810, 39824, 39838, 39848, 39870, 39876, 39883, 39894, 39908, 39920, 39934, 39946, 39950, 39954, 39961, 39972, 39984, 40000, 40014, 40022, 40026, 40030, 40046, 40060, 40074, 40088, 40102, 40118, 40122, 40126, 40130, 40134, 40148, 40162, 40173, 40184, 40198, 40212, 40220, 40227, 40238, 40250, 40270, 40276, 40292, 40312, 40317, 40328, 40342, 40357, 40368, 40382, 40396, 40410, 40421, 40432, 40446, 40454, 40476, 40481, 40492, 40511, 40522, 40536, 40549, 40560, 40571, 40582, 40591, 40605, 40617, 40627, 40635, 40696, 40788, 40888, 40968, 40970, 40994, 41026, 41158, 41162, 41164, 41166, 41170, 41172, 41176, 41178, 41180, 41196, 41208, 41210, 41296, 41300, 41302, 41304, 41306, 41310, 41312, 41314, 41318, 41320, 41324, 41326, 41334, 41350, 41362, 41366, 41386, 41506, 41518, 41530, 41540, 41558, 41570, 41588]
def nodeHeaders : Array (Array Nat) := #[nodeHeaders_0, nodeHeaders_1, nodeHeaders_2, nodeHeaders_3, nodeHeaders_4, nodeHeaders_5, nodeHeaders_6, nodeHeaders_7, nodeHeaders_8, nodeHeaders_9, nodeHeaders_10, nodeHeaders_11, nodeHeaders_12, nodeHeaders_13, nodeHeaders_14, nodeHeaders_15, nodeHeaders_16, nodeHeaders_17, nodeHeaders_18, nodeHeaders_19, nodeHeaders_20, nodeHeaders_21, nodeHeaders_22, nodeHeaders_23, nodeHeaders_24, nodeHeaders_25, nodeHeaders_26, nodeHeaders_27]
private def flatEdges_0 : Array Nat := #[31752193, 31531009, 30081026, 30089219, 30433281, 28499970, 28549125, 28737541, 29138949, 30089221, 30007298, 30031875, 28180485, 29523970, 29540355, 25862149, 25174019, 25174021, 28549125, 25174021, 30081029, 974852, 3424262, 5087239, 6389768, 18530313, 19562506, 21176331, 21225484, 23003149, 24485901, 25174030, 30064641, 30269441, 30433281, 30269441, 25174032, 28491778, 28549137, 28737554, 29138962, 30089234, 28180498, 25862162, 31490049, 29401110, 25174033, 28549138, 25174034, 30081042, 3424275, 6389780, 19562517, 20922391, 21168139, 21225496, 23003161, 24485913, 25174042, 29401106, 20922396, 30416897, 28205086, 28549125, 28073986, 28180498, 28549138, 30031890, 28549138, 28549125, 25780226, 25862162, 26001426, 26189842, 26918930, 27025426, 28549138, 29540370, 26017822, 28549125, 25174034, 25862162, 28180498, 28549138, 30425089, 25174054, 25485342, 28549125, 28491781, 28499986, 28549125, 30687234, 31211521, 30269445, 30433281, 30687274, 30433282, 4562952, 4726815, 5087264, 5611540, 7684116, 8232993, 8503330, 14327842, 18472970, 18530339, 18808868, 20791308, 20807717, 20865037, 20897805, 20922407, 21004301, 21012505, 21086221, 21094425, 21168141, 21176345, 21225485, 21938189, 21946393, 24076301, 24084505, 25174056, 28532777, 28549163, 28581932]
private def flatEdges_1 : Array Nat := #[25485330, 20922414, 30326785, 25174064, 25247762, 20922417, 19562509, 29327382, 28205074, 25174064, 28008466, 18530327, 18702359, 18808884, 18989084, 19406901, 19587126, 21225485, 18808855, 25174034, 28180498, 30007314, 18808855, 19472395, 19562553, 21225497, 25174074, 18808855, 18997271, 18808860, 18808855, 18997276, 19562521, 26017810, 18808896, 18530315, 25174034, 25862162, 18472973, 18530371, 20807705, 18530329, 25174064, 25747474, 18808902, 29564950, 18808904, 21225497, 30138369, 29401163, 29556758, 30081026, 30089219, 18808908, 20856855, 20881431, 21225485, 22388743, 21225485, 29523986, 21225497, 25174095, 30687235, 21225485, 29524009, 29540433, 20807705, 25174097, 25174059, 30433283, 25174102, 974875, 1015837, 3424301, 3498031, 3735602, 4562995, 4726839, 4784184, 4808760, 4915256, 5087291, 5152824, 5226556, 5267516, 5341240, 5357629, 5365822, 5611583, 5709880, 6291521, 6324290, 6389828, 6537285, 6553671, 7684159, 7782456, 7856201, 8036408, 8052796, 8069182, 8175672, 8233034, 8503373, 9224261, 12271685, 14327886, 16023621, 18530384, 18808914, 19562579, 20791374, 20807754, 20922446, 21209172, 21225557, 21258327, 20922393, 3735641, 3424303, 3424345, 18808853, 20856857, 18808857, 3424349, 6389854, 29270034, 18530332]
private def flatEdges_2 : Array Nat := #[18808928, 30269441, 31490049, 29401186, 18808931, 18997276, 18808860, 18997276, 29564946, 18808934, 30105601, 29401192, 29556754, 18808937, 20856860, 974877, 4726881, 4784189, 4915261, 5087293, 5226596, 5267557, 5341245, 5365821, 5709885, 7782461, 7856231, 8036413, 8052836, 8069181, 8175677, 8503402, 24231961, 3424364, 20971545, 3424366, 8503352, 8503357, 3424281, 28180498, 28549138, 30031890, 25862162, 26001426, 26189842, 26918930, 27025426, 28549138, 29540370, 30269441, 30326785, 30416897, 31490049, 25174133, 25247762, 25468946, 25862162, 28180498, 28549138, 29360146, 28491794, 28508178, 28532754, 28540946, 28549138, 28557330, 28573714, 28581906, 28745746, 29147154, 30097426, 28221458, 28573714, 28557330, 30269442, 4562964, 4726899, 5128212, 5226516, 5529620, 5955604, 6152217, 6438932, 7602196, 7741460, 8503329, 11935764, 12009492, 12746772, 13279252, 14327841, 18472981, 18808948, 19185689, 19619861, 20619289, 20693017, 20758553, 20766745, 20783129, 20791320, 20807705, 20815929, 20824089, 20840473, 20856899, 20865049, 20873241, 20889625, 20897817, 20906009, 20914201, 20922486, 20938777, 20946969, 20963353, 20971545, 20987929, 20996121, 21004313, 21028889, 21045273, 21053465, 21061657, 21069849, 21086233, 21102617, 21119001]
private def flatEdges_3 : Array Nat := #[21127193, 21135385, 21143577, 21168153, 21184537, 21209113, 21217305, 21225497, 21233689, 21250073, 21258265, 21938201, 21962777, 21979161, 21987353, 21995545, 22003737, 22192153, 22773785, 23011353, 24076313, 24092697, 24109081, 24117273, 24125465, 24133657, 24150041, 24231961, 24494105, 25174135, 25862264, 25894932, 28180601, 28549138, 28582010, 18808855, 19562553, 21225497, 25174074, 28221458, 18472985, 18808899, 19619865, 20856857, 20922393, 21250073, 25174141, 25894930, 20815897, 20922393, 21233689, 25174143, 29302802, 21225497, 25174145, 30269443, 25174147, 2957426, 3424379, 3498073, 3719257, 4563007, 4726908, 5128255, 5226559, 5529663, 5652543, 5955647, 6389886, 6438975, 6537310, 7602239, 8503370, 9224286, 11935807, 12009535, 12140607, 12271710, 12746815, 14327882, 16023646, 18808912, 19562624, 20791370, 20922498, 21225497, 21258372, 20922393, 20987929, 3424390, 20922393, 20938777, 3424392, 3424345, 4726845, 3424350, 4726809, 3424396, 6553694, 29556754, 18808975, 8503440, 6570078, 3424325, 18808857, 25174141, 2728050, 3424404, 6570078, 9248862, 20922393, 21217305, 3424407, 5226590, 19587097, 4726938, 19619865, 5226652, 5709980, 7782556, 20922393, 21053465, 3424414, 5087257, 3424416, 5226521, 5529625, 3424418]
private def flatEdges_4 : Array Nat := #[5226521, 3424420, 5226590, 8503389, 5226557, 8052797, 4726853, 5226590, 7602270, 5226590, 7782494, 26026002, 18809002, 18161689, 18808857, 19619865, 8232980, 18530329, 25133074, 25174133, 25862162, 28008466, 28180498, 29360146, 25174114, 25174054, 25485342, 28082194, 30269445, 8232980, 17973301, 18153497, 18513945, 18530478, 18571289, 18702511, 18809008, 18989081, 19480601, 20791309, 20807705, 25174193, 28180658, 28221484, 18809007, 25174114, 25862162, 28180498, 29360146, 28106770, 18530329, 18809013, 18997273, 19505177, 20856857, 25174198, 18530329, 18702361, 25174133, 25747474, 25862162, 26001426, 26804242, 26968082, 28180498, 29360146, 28074002, 28106770, 28180498, 28221458, 28573714, 30056466, 8503316, 13475860, 14327828, 18161689, 18399257, 18473017, 18530329, 18620441, 18669593, 18735129, 18809017, 18997273, 19021849, 19152921, 19210265, 19226649, 19333145, 19472409, 19505177, 19562521, 19619865, 20725785, 20791321, 20807705, 20856899, 20922393, 21045273, 21250073, 21831705, 21848089, 21979161, 22388756, 24043545, 25174202, 27435133, 28180498, 28221562, 18669593, 18808857, 25174141, 18735129, 18808857, 19619865, 18784281, 18808857, 18808850, 30105601, 30269441, 30326785, 30416897, 30507009, 30572545, 30932993, 31121409, 31342593, 31490049]
private def flatEdges_5 : Array Nat := #[20422674, 25124882, 25133074, 25149458, 25157650, 25174208, 25247762, 25468946, 25731090, 25862162, 26001426, 26132498, 26804242, 26968082, 28000274, 28180498, 28549138, 28590098, 29360146, 29401110, 29884434, 30031890, 25174034, 29360146, 25174034, 26001426, 28106770, 28172306, 28532754, 29999122, 30269482, 9642175, 18063485, 18169881, 18202649, 18423833, 18530329, 18563097, 18645017, 18718745, 18767897, 18784281, 18809025, 18898969, 18915353, 18923545, 18931737, 18939929, 18956313, 18997423, 19095577, 19128345, 19144729, 19152921, 19210265, 19316761, 19505346, 19603481, 19914777, 20332569, 20463641, 20725785, 20857027, 21209113, 21831705, 24027161, 25174212, 28106874, 28180677, 18808857, 18997273, 18809007, 18956313, 18997423, 18809007, 18997273, 25133074, 25174046, 18530329, 18718745, 18809034, 18472985, 18808857, 19505177, 19619865, 21119001, 21209113, 25174141, 18809026, 19316761, 19505346, 18808857, 20856857, 25174141, 18808857, 19603481, 30105601, 30269441, 31490049, 25149458, 25157650, 25174224, 26247186, 28180498, 29360146, 30031890, 18063485, 18530329, 18809041, 18997273, 19505177, 21119001, 25174198, 18809026, 19505177, 26026002, 26214418, 18809044, 28540946, 20922393, 25174230, 18530329, 18808878, 18169881, 18530329, 18767897, 18808881, 25174034]
private def flatEdges_6 : Array Nat := #[25247762, 18809050, 28106770, 28221458, 28532754, 18472985, 18808857, 19619865, 24109081, 25174236, 18808857, 24027161, 25174198, 28106874, 28172306, 18808857, 25174239, 18808899, 19619865, 20856857, 25174224, 26001426, 28180498, 29360146, 18063485, 18530329, 18809058, 18997273, 19505177, 24109081, 25174198, 18808899, 25174224, 26189842, 28180498, 29360146, 29401110, 28106770, 29999122, 18522137, 18530329, 18784281, 18792473, 18809061, 18997273, 19505177, 24223769, 25174246, 29999122, 18808857, 25174248, 18808857, 25174198, 18808889, 30105601, 30269441, 25174252, 18809069, 14327816, 18530325, 20807705, 28180498, 30031890, 28573714, 28581906, 28868626, 13475860, 13910036, 14328048, 16539668, 18808853, 20791321, 20799513, 20815897, 20856857, 20922393, 21061657, 21069849, 21119001, 21143577, 21250073, 21258265, 21995545, 22003737, 22315028, 22634516, 24109081, 24133657, 25174257, 27435133, 27541524, 28180722, 31637505, 28205086, 28221684, 30064641, 30105601, 29360129, 25174262, 25288722, 25370642, 25763858, 25862242, 25870354, 25911314, 26001426, 26189842, 26247186, 26886162, 26918930, 27025426, 27074578, 28180584, 28475410, 28491778, 28549138, 28680210, 28737554, 28754167, 29073426, 29138962, 29360232, 29540370, 29605906, 29884434, 30031976, 30089234, 25174120]
private def flatEdges_7 : Array Nat := #[25862162, 27435026, 20856850, 25174114, 25346066, 25468946, 25731090, 25862162, 26001426, 26132498, 26804242, 26918930, 26968082, 28180498, 28549138, 29360146, 25174034, 27025426, 25174034, 26189842, 25174034, 29540370, 28073986, 28180498, 30031890, 28106856, 28532754, 28729362, 29130770, 29999208, 30072850, 28106770, 28532754, 28106770, 28172306, 29999122, 28753922, 28860434, 29736978, 28786706, 13475848, 14328053, 14925844, 18440213, 18530325, 18809080, 18997269, 19030041, 19152917, 19169301, 19177497, 19210261, 19316757, 19505401, 19915002, 20422907, 20725781, 20750361, 20791309, 20807705, 20857084, 20881583, 20930585, 20955161, 20979737, 21045501, 21119230, 21209343, 21651581, 21831701, 21979203, 22183961, 22388992, 22765593, 22994969, 23052308, 24027157, 24109123, 24141849, 24223769, 24477721, 25174273, 25862402, 27435267, 28107012, 28180741, 28532858, 28549317, 25862162, 27025426, 18809095, 20856857, 21045273, 25862162, 27025426, 29540370, 18809097, 20856857, 21045273, 21209113, 18809082, 18808853, 20856857, 20922393, 18530361, 18808857, 20856857, 18530325, 20807705, 28221470, 18530325, 20791309, 20807705, 24248340, 26403088, 25862162, 26918930, 18809106, 20856857, 18808853, 20856857, 21979161, 25862162, 26918930, 27025426, 18809109, 20856899, 21045273]
private def flatEdges_8 : Array Nat := #[21979161, 26189842, 18809111, 21119001, 20922393, 21987353, 25780242, 25788434, 25804818, 25862162, 25894930, 26026002, 26214418, 26927122, 26943506, 27050002, 28565522, 28581906, 29564946, 30687233, 30269723, 27541522, 18808853, 20643865, 20660249, 20791321, 20807705, 20815897, 20824089, 20848665, 20856857, 20922393, 21037081, 21069849, 21110809, 21143577, 21241881, 21258265, 21413913, 21446681, 21970969, 22003737, 23945241, 23978009, 24100889, 24133657, 25174298, 25862428, 25895034, 26370333, 26403066, 25862162, 26918930, 28549138, 26001426, 25813010, 25968658, 25976850, 25985042, 25993234, 26181650, 26238994, 28516370, 28524562, 29515794, 29868050, 30433281, 30687233, 26279954, 27893778, 30269730, 30556161, 30687233, 30269732, 30687233, 30269734, 27435026, 28860434, 29736978, 29163538, 29909010, 20676633, 20791309, 20807705, 20824121, 20832281, 21020697, 21110809, 21192729, 21200921, 21389337, 21397529, 21430297, 21479449, 21954585, 22143001, 24100889, 24166425, 24215577, 24256799, 24813856, 25174305, 25780265, 25862435, 25894956, 25976954, 26001701, 26190119, 26280232, 26362106, 26919207, 27025703, 27435305, 28549415, 29540647, 20807705, 20922381, 25174059, 30433281, 30687233, 30269740, 20856857, 20922393, 22388761, 24256537, 25174317, 25174194, 30433281]
private def flatEdges_9 : Array Nat := #[31211521, 30269744, 25174321, 30433281, 30556161, 30687233, 26279954, 30269747, 24256537, 24813593, 25174324, 25862439, 31531009, 31752193, 25460754, 30269445, 30433590, 25174327, 25174311, 25174198, 26279954, 30269734, 25174331, 24354829, 24256537, 24354841, 24281113, 24248345, 29163538, 24256569, 24510489, 25174337, 24240141, 24248345, 24256537, 27893778, 30269734, 25174341, 25174277, 28532754, 25977014, 26280264, 28533031, 28582066, 27435190, 3711065, 4104285, 4112473, 4276313, 4292673, 4366507, 4399173, 4431966, 4448350, 4464812, 4472926, 4481118, 4513861, 4546654, 4554846, 4563012, 4604077, 4636766, 4644958, 4661317, 4694085, 4726963, 4743237, 4776005, 4784222, 4792414, 4808884, 4841541, 4882526, 4898910, 4907102, 4915383, 4964536, 4988997, 5013573, 5029957, 5046366, 5062725, 5079109, 5087419, 5095518, 5103710, 5111902, 5128261, 5152948, 5161148, 5193917, 5202014, 5210302, 5218398, 5226694, 5234782, 5242974, 5251166, 5259463, 5267656, 5275742, 5283934, 5292126, 5300318, 5308510, 5316702, 5324894, 5333086, 5341385, 5357662, 5365961, 5406814, 5439557, 5455941, 5480517, 5529803, 5537886, 5546078, 5554270, 5562462, 5570654, 5611724, 5628109, 5636190, 5660878, 5668958, 5677263]
private def flatEdges_10 : Array Nat := #[5685342, 5693534, 5701726, 5710034, 5718110, 5726302, 5759070, 5783646, 5808197, 5824581, 5865541, 5873733, 5890142, 5914693, 5955653, 6053982, 6062174, 6103109, 6119493, 6135902, 6176862, 6185171, 6201413, 6226014, 6234181, 6324293, 6332485, 6348869, 6357086, 6389829, 6438981, 6512734, 6521043, 6529118, 6561886, 6570053, 6684766, 7225409, 7274709, 7348439, 7364701, 7372894, 7381086, 7512133, 7528517, 7577816, 7602393, 7610462, 7618779, 7626846, 7635038, 7643230, 7684317, 7700702, 7708766, 7716958, 7725280, 7749857, 7757918, 7766110, 7774302, 7782627, 7790686, 7798878, 7856221, 7864414, 7946334, 7962718, 7987294, 7995486, 8020062, 8028254, 8036580, 8044638, 8052967, 8061022, 8069214, 8101982, 8110313, 8118366, 8126698, 8134750, 8143059, 8151134, 8159467, 8167518, 8175854, 8184047, 8233203, 8503558, 8691805, 8921157, 8962312, 9044062, 9216094, 9248837, 9273438, 9314570, 9502814, 9740382, 9822475, 10027101, 10854494, 11346188, 11845701, 11862085, 11919429, 11927621, 11936013, 11944030, 11952197, 12009541, 12067086, 12075102, 12107845, 12140613, 12156997, 12197957, 12230725, 12279877, 12296261, 12656709, 12664901, 12681310, 12722245, 12746821, 12845150, 12853342]
private def flatEdges_11 : Array Nat := #[13033541, 13246533, 13279301, 13295685, 13451333, 13476111, 14328081, 14926092, 16048197, 16892179, 17047828, 17465622, 17719576, 18120985, 18473043, 18530590, 18809130, 20791595, 20807982, 20816175, 20824370, 20857141, 20922680, 21045561, 21070127, 21119289, 21143855, 21209401, 21258543, 21397818, 21979452, 22004015, 22200637, 22217022, 22266175, 22315328, 22348096, 22389058, 22634819, 23052612, 24109382, 24133935, 24256839, 25174345, 26280266, 18808878, 26402941, 4727116, 5226590, 5529694, 5546078, 14328141, 8503390, 8503389, 18808881, 4727121, 5480542, 6389854, 6389829, 8503352, 8233023, 19406873, 19562521, 25174145, 31670273, 30687254, 31490391, 29401432, 6389829, 7856184, 8233023, 8503356, 8691774, 18530646, 18809177, 19562799, 19619927, 19562521, 25174145, 6389854, 18809179, 8503352, 8691774, 8503358, 22388761, 25174034, 6291550, 6390030, 6537310, 8503359, 11599966, 13475903, 14327871, 15966302, 16375964, 18473023, 18809179, 19562847, 19619972, 18809027, 20856857, 29302802, 29401110, 29876242, 30007314, 30269462, 31490049, 31531010, 19398681, 19562553, 21225497, 22634519, 22855705, 25092124, 25174370, 29302906, 29360259, 29401443, 25174213, 28106881, 6275166, 6389854, 6537569, 8503352, 9166942, 11599966, 14327864, 15966302]
private def flatEdges_12 : Array Nat := #[18809188, 19505284, 19562853, 25174374, 19505284, 6537310, 18809179, 18808916, 20422674, 25174114, 25346066, 25468946, 25731090, 25862162, 26132498, 26189842, 26804242, 26968082, 27025426, 28180498, 29360146, 29540370, 18440217, 18530329, 18809195, 18997273, 19152921, 19210265, 19316761, 19505177, 20725785, 20742169, 20856899, 21045273, 21119001, 21209113, 21831705, 24027161, 25174198, 18808899, 20856857, 18808857, 25174300, 26279954, 30269730, 24256537, 25174383, 25862439, 7364702, 7856222, 8036446, 8183877, 8233054, 8503660, 8691806, 8962142, 9314398, 10027102, 11346014, 13475909, 14327877, 14925918, 16891998, 17047646, 17465709, 17719390, 18530670, 18809200, 20857145, 8503352, 18530436, 18808919, 18808964, 24813593, 25174309, 8503649, 18809204, 25174145, 18809206, 25174374, 29302802, 30007314, 19562521, 25174392, 9281630, 18809209, 29302802, 29401110, 29810710, 30269462, 31490049, 31531010, 19562521, 25092124, 25174395, 29401468, 8503352, 9224286, 14327864, 18809213, 18809206, 18808895, 14327859, 18808855, 19562553, 25174074, 22315033, 22634521, 23101465, 25174301, 13475903, 13910079, 14328194, 16375964, 16539711, 19562883, 14327864, 18808899, 24109081, 25174034, 26918930, 18809223, 20856857, 29401110, 30007298, 30031875, 18809225, 18997271]
private def flatEdges_13 : Array Nat := #[19562509, 30056470, 31490049, 31506433, 31637505, 29327382, 29335574, 29343766, 29351958, 29384726, 29392918, 29401484, 30048278, 28221462, 31506433, 25174415, 28016662, 29999126, 30015510, 18383243, 18530327, 18563095, 18702359, 18784279, 18809229, 18939927, 18956311, 18989084, 18997271, 19406901, 19415438, 19505175, 19587126, 19603479, 19620240, 28106775, 28172311, 29401489, 18808899, 21979161, 18808931, 29360146, 29401110, 30031890, 18809237, 19095577, 19505346, 19603481, 25174248, 25174034, 28549138, 29302786, 29360131, 29401110, 29302785, 25174425, 29360146, 29302888, 29523986, 29597714, 29876242, 30007400, 30081042, 29302802, 29523986, 29302802, 29401110, 30007314, 29736978, 29679634, 29564950, 29622294, 29638678, 29671522, 29687830, 29786134, 29810710, 30236694, 31531010, 19562745, 20922391, 21151769, 21168139, 21225879, 21610519, 22077463, 22200728, 22315031, 22388759, 22462487, 22478871, 22528023, 22634519, 22683676, 22708247, 22945817, 23003161, 23019930, 23093659, 23199767, 23568407, 24420377, 24485913, 25174428, 25862557, 25894935, 27090967, 27213847, 27369571, 27385879, 27435422, 27541527, 28860545, 28934167, 29303199, 29360544, 29401505, 29524090, 29540483, 29565346, 29810710, 22634519, 22708247, 27541527, 29401508, 22388747, 23019531, 23093273]
private def flatEdges_14 : Array Nat := #[25174432, 20856857, 22388793, 23052313, 25174277, 25174074, 28532815, 9166941, 9224582, 9281630, 11599965, 12009528, 12238942, 12272008, 12492856, 12746808, 13451320, 13476234, 13631544, 13721656, 13910072, 14057532, 14082104, 14147640, 14180408, 14213176, 14303288, 14328210, 14475320, 14491704, 14630968, 14753892, 14803004, 14901304, 14925887, 15024184, 15220792, 15573048, 15605916, 15966301, 16023955, 16072798, 16089144, 16212024, 16368020, 16376214, 16465976, 16539708, 17219640, 17416248, 18809251, 18997669, 19472806, 19505575, 19562920, 20856962, 21209220, 21225829, 22389161, 25174442, 27435366, 14327869, 28016658, 18808855, 18997347, 19415165, 19620269, 22634519, 27541527, 29401508, 29810706, 22634524, 22708252, 27541532, 29401520, 13475902, 14057528, 14328238, 14753853, 14803006, 16539710, 18809263, 18997681, 16375902, 18809158, 23093273, 25174432, 14327864, 16376019, 18809269, 16539717, 18808855, 19603484, 14328248, 16375902, 19619889, 14328250, 16375877, 18530367, 24256537, 25174311, 16891998, 17465438, 18809277, 29909014, 29925398, 24256535, 24305687, 26279959, 26361879, 29401535, 28172316, 18809280, 19562816, 26362305, 17047646, 17465438, 18809148, 29909010, 24510489, 25174468, 18809285, 20824089, 25976961, 26280015, 29524263, 27435137, 19562951]
private def flatEdges_15 : Array Nat := #[21225917, 21397878, 25174472, 26280393, 22389060, 49242, 131163, 139356, 147548, 303199, 663659, 852077, 860271, 884848, 917617, 974981, 983175, 999561, 1015946, 1032331, 1073293, 1204366, 1261713, 1278098, 1310867, 1343627, 1368203, 1376405, 1384587, 1392779, 1507470, 1556630, 1630360, 1646687, 1654923, 1663115, 1786009, 2310256, 2547867, 2637981, 2695327, 2728097, 2736269, 2744483, 2777253, 2908326, 3342503, 3375257, 3383464, 3399849, 3408041, 3424587, 3498318, 3539279, 3596624, 3621199, 3719334, 3735890, 4104531, 4350097, 4563284, 4604245, 4653168, 4727130, 4841584, 4915548, 4964701, 5021809, 5030238, 5087584, 5226855, 5529712, 5628264, 5661011, 5710185, 5955696, 6275408, 6308175, 6324586, 6390129, 6398287, 6439282, 6455631, 6521203, 6537589, 6733936, 7602288, 7700855, 7782778, 8053118, 8126847, 8159616, 8184193, 8233348, 8266117, 8397189, 8479109, 8503723, 8626565, 8651141, 8683948, 8692146, 8798643, 9224628, 9314742, 9388471, 9421241, 9437627, 11936188, 12272062, 14328258, 16024003, 16376262, 18809290, 19562955, 5226590, 7602270, 4726878, 14327964, 974940, 3424717, 3736014, 9437647, 3424409, 4727116, 5226590, 5529694, 14328141]
private def flatEdges_16 : Array Nat := #[974940, 3424722, 3424718, 31490049, 29401557, 18809302, 14328279, 8503768, 3424409, 8503685, 20922393, 25174143, 4563038, 4726878, 4915294, 4989022, 5062750, 5226590, 5529694, 5955678, 6439006, 7602270, 12009566, 12746846, 18809307, 3424732, 4915294, 5226590, 3424734, 14327828, 20922393, 4792414, 4915294, 5226590, 8503776, 14327871, 3424737, 8503778, 4726853, 5226590, 3424740, 25174114, 29401106, 18809318, 18997273, 25174034, 29401106, 18809320, 4726853, 4915294, 5087326, 5226983, 5267655, 5341278, 5365854, 5709918, 7782494, 8053225, 8503389, 29401383, 7856189, 8503396, 8691773, 18809323, 8503357, 8691773, 22634524, 25174044, 29401106, 8503357, 14327869, 18809326, 29810706, 30269441, 25174044, 29401584, 8503357, 14327869, 18809329, 30056466, 30269441, 30572545, 30932993, 31121409, 31490049, 29261842, 29270034, 29286418, 29335570, 29351954, 29384722, 29392914, 29401588, 30048274, 18383347, 18530332, 18563100, 18784284, 18809333, 18939932, 18956316, 18997347, 19415165, 19505180, 19620269, 28106780, 29401320, 29564946, 29622290, 29638674, 29786130, 29810786, 30236690, 20922396, 21610524, 22077468, 22200348, 22315036, 22388764, 22634595, 22708252, 23199772, 23568412, 25894940, 27090972, 27213852, 27435036, 27541603]
private def flatEdges_17 : Array Nat := #[28934172, 29401591, 12009533, 12492861, 12746813, 13451325, 13475940, 13631549, 13721661, 13910077, 14057876, 14082109, 14213181, 14303293, 14328310, 14491709, 14630973, 14753853, 14803044, 14901309, 15024189, 15220797, 15573053, 16089149, 16212029, 16375869, 16539748, 17219645, 17416253, 18809336, 18997681, 22634524, 27541532, 29401520, 13475901, 14327908, 14803005, 16539709, 18809338, 24256540, 26279964, 29401540, 18809340, 884849, 974986, 2310257, 3424746, 4563057, 4727276, 4841585, 4964845, 5030001, 5226991, 5529713, 5955697, 6390095, 6439025, 6733937, 7602289, 8053234, 8233388, 8266156, 8479148, 8503801, 8626604, 8651180, 8692219, 9314732, 14328317, 18808860, 19619865, 14328319, 8503808, 18809243, 19505177, 14328322, 3424734, 6439247, 8503811, 14327933, 8503813, 3424774, 8503724, 14327990, 18808959, 4915294, 5226590, 8503816, 18808961, 14328330, 3424777, 8503819, 30269441, 25174541, 20922894, 3424783, 18808833, 4915729, 5227025, 18530830, 18809358, 25174017, 9912853, 18809358, 25862669, 18809367, 20857358, 20496917, 20537877, 3842578, 4727315, 4792852, 4915734, 5087764, 5227030, 5292564, 5571092, 5710356, 7643668, 7782932, 8053268, 8503832, 18809369, 25591809, 25174555, 18809372, 8503828, 975376]
private def flatEdges_18 : Array Nat := #[3424794, 4915741, 5227037, 6390302, 8503685, 3424591, 4726878, 5226590, 3424801, 8052830, 3424803, 3424592, 6390095, 4726853, 5226590, 8503389, 974940, 3424806, 6390095, 4915294, 3424808, 18809026, 8503850, 3424811, 3424591, 8503679, 974940, 3424422, 6390095, 25174034, 30269441, 20922927, 20922393, 25174034, 18472985, 18808899, 19619865, 20856857, 20922393, 25174141, 25174133, 25247762, 25468946, 25862162, 28180498, 29360146, 28074002, 28106770, 28180498, 28221458, 28581906, 30056466, 8503316, 14327828, 18161689, 18399257, 18432025, 18473017, 18497561, 18530329, 18620441, 18669593, 18735129, 18809395, 18997273, 19021849, 19161113, 19226649, 19333145, 19472409, 19505177, 19562521, 19619865, 20733977, 20791321, 20815897, 20856857, 20922393, 21258265, 21848089, 24043545, 25174580, 28180498, 28221562, 18472985, 18808857, 18472985, 18808857, 19619865, 20922393, 25174141, 18472985, 18808857, 19619865, 21143577, 25174141, 18808857, 19619865, 18472985, 18808857, 19619865, 21069849, 25174141, 18472985, 18808857, 19619865, 20922393, 21258265, 25174141, 18472985, 18808857, 19619865, 24133657, 25174141, 14327828, 18808853, 20856857, 20922393, 28581906, 13475860, 14328048, 15024148, 16539668, 18808853, 20791321, 20815897, 20856857, 20922393]
private def flatEdges_19 : Array Nat := #[21069849, 21143577, 21258265, 22003737, 22315028, 22634516, 24133657, 25174590, 27435133, 27541524, 28180722, 14327828, 20922393, 21069849, 18472985, 18808857, 19619865, 22003737, 25174141, 29196306, 18808853, 20791321, 20815897, 20856857, 20922393, 21069849, 21143577, 21258265, 22003737, 24133657, 24256532, 24354836, 25174590, 26370173, 26402836, 28181058, 20922393, 21143577, 20815897, 20922393, 25174143, 25780242, 25788434, 25862162, 25894930, 26026002, 26214418, 26943506, 27050002, 28581906, 29564946, 20660249, 20791321, 20815897, 20856857, 20922393, 21069849, 21143577, 21258265, 21446681, 22003737, 23978009, 24133657, 25174598, 25862162, 25895034, 26370333, 26403066, 20922393, 21258265, 25174143, 30433281, 30539777, 30687233, 30998529, 31211521, 31334401, 31531009, 31752193, 25485330, 25591826, 25894930, 26402834, 27541522, 28221458, 28581906, 29401106, 29450258, 30270025, 21258265, 22634521, 24354841, 24895513, 25174602, 26402834, 30269441, 25174604, 24354841, 29212690, 24240153, 24256537, 24281113, 24354841, 24559641, 25174607, 24354841, 24559641, 27541522, 30269441, 25174610, 28934162, 25174612, 28221458, 28581906, 25895510, 28222014, 28581906, 28934735, 3735641, 3842608, 4260401, 4300889, 4399198, 4513886, 4563506, 4603998, 4661342, 4694110]
private def flatEdges_20 : Array Nat := #[4727349, 4743262, 4776030, 4841566, 4915294, 4964446, 4989022, 5029982, 5062750, 5079134, 5087326, 5128758, 5227063, 5439582, 5455966, 5480542, 5530168, 5710393, 5824606, 5865566, 5873758, 5914718, 5956154, 6070366, 6119518, 6234206, 6324318, 6332510, 6389854, 6439483, 6570078, 7225433, 7512158, 7528542, 7577694, 7602748, 7782548, 8052830, 8184381, 8503871, 8921182, 9248862, 9437760, 9912409, 10633305, 11255897, 11862110, 11919454, 11936310, 11952222, 12010039, 12083294, 12157497, 12230750, 12296286, 12345433, 12656734, 12664926, 12722270, 12747329, 12861534, 13033566, 13295764, 13451358, 13476108, 14328387, 15024217, 16048222, 16540228, 17555545, 18014297, 18473541, 18809415, 19620424, 19996761, 20545625, 20611161, 20791857, 20815897, 20856857, 20922955, 21069849, 21143577, 21258265, 22004301, 22200910, 22315326, 22389326, 22635088, 23200337, 23568974, 24134227, 24355413, 25174615, 6389854, 8503359, 14327871, 18473023, 18809179, 19562521, 19619972, 8183902, 8503390, 13475934, 14327902, 18808857, 13475903, 14328194, 15024191, 16375964, 16539711, 19562883, 14327964, 16539742, 14327871, 16375902, 26402834, 24256537, 24354841, 24543257, 25174622, 19563103, 25591826, 25174625, 1212508, 1310859, 1507420, 2162780]
private def flatEdges_21 : Array Nat := #[2588764, 2728077, 2949212, 3145820, 3424856, 3498446, 3719630, 4563283, 4727385, 6390362, 6439283, 8184290, 8503899, 9388636, 9437789, 14328416, 20922978, 4726983, 3424868, 4726878, 4964446, 3424870, 3424718, 8503724, 14327902, 3424873, 14327833, 8503915, 3424876, 5226590, 8052830, 29401110, 31490049, 18809455, 14328432, 3424878, 8503921, 8503724, 7602270, 3424884, 3424425, 3424422, 6390095, 5087326, 3424888, 3424806, 6390095, 5226590, 6570078, 3424891, 7782494, 3424893, 18808853, 8503935, 3424896, 8503390, 18809145, 3424898, 1695883, 3424591, 1728651, 3424591, 5226590, 8503390, 3424902, 18809391, 19275801, 25174034, 3842696, 8503390, 14327902, 18809481, 2310283, 3424906, 8503531, 3424908, 8503530, 3424910, 4726853, 4776030, 4915294, 5087326, 5226590, 5709918, 6234206, 6570078, 7577694, 7602270, 7782494, 8052830, 8503389, 8921182, 9248862, 3424912, 3736014, 6390095, 8503685, 9437619, 14328322, 16048222, 16539742, 3424717, 6439247, 8503954, 9437843, 18808857, 19505177, 4727445, 3424918, 4563038, 4726932, 5226590, 5529694, 5709918, 5955678, 6439006, 7602270, 12009566, 12157022, 12746846, 18809416, 3424920, 3424875, 5226590, 7602270, 14327877, 2744986, 3424923]
private def flatEdges_22 : Array Nat := #[22634521, 25174301, 4726878, 11452510, 13475934, 14327956, 16539742, 18809501, 2310283, 2728602, 3424926, 27213842, 27541522, 22634521, 25174688, 4726878, 13475934, 14328042, 16539742, 18809505, 2392203, 2777754, 3424930, 14328191, 3424409, 7119183, 8503731, 9437801, 8503913, 14327999, 22315033, 22634521, 25174301, 9642663, 13475934, 14328043, 15409246, 16539742, 18809512, 18809156, 4727119, 6807887, 7914089, 8503977, 14328490, 27090945, 25174700, 18809517, 8503982, 3424943, 5226590, 7782494, 8052830, 3424945, 13475934, 14327902, 8503987, 5087326, 5226590, 8503389, 3424949, 6390095, 4726853, 4915294, 5087326, 5226590, 5709918, 7782494, 8052830, 8503389, 3424951, 6390095, 8503685, 27435036, 13475901, 14327869, 18809529, 8503994, 8503321, 3424956, 25174114, 28180498, 29360146, 18530329, 18809534, 18997273, 19505177, 25174198, 26279954, 24256537, 25174720, 5226590, 8233054, 8503999, 8691806, 9314398, 18809537, 18809179, 2745021, 3424962, 8504003, 25174720, 8503530, 18809541, 2777789, 3424966, 8503679, 4726853, 14327962, 3424968, 8504009, 4726853, 4915294, 5087326, 5227065, 5710393, 7618654, 7782494, 8052830, 8503389, 8503452, 25174038, 18808855, 19587097, 19620557, 14328526, 16375964, 3424971]
private def flatEdges_23 : Array Nat := #[6390095, 6439628, 8504015, 8692175, 29401106, 30048274, 18809553, 14328530, 8504019, 18809243, 19505177, 19619865, 27541522, 28934162, 22634521, 23199769, 25174742, 13475996, 14328533, 15622300, 16539804, 19620567, 3424425, 4727500, 6439247, 8504024, 6390095, 4726878, 5873758, 3424987, 5226590, 5529694, 8503872, 3424989, 8503778, 19275801, 22388761, 5226590, 8233579, 8504031, 3424992, 13475865, 14327833, 15736857, 16539673, 22634521, 25174301, 25174622, 4727484, 6030012, 8504034, 14328547, 3424996, 13475865, 14327833, 15753241, 16539673, 22634521, 25174688, 4727484, 8504038, 14328517, 14328182, 3424999, 8504040, 3424409, 8503731, 8503759, 8503955, 4563279, 4727119, 8503987, 25862162, 30269441, 18809582, 8504047, 3425008, 20856857, 8504050, 3425011, 5226590, 5709918, 7782494, 3425013, 28753921, 25174775, 25862162, 18809592, 20856857, 4726853, 4915294, 5087326, 5226707, 5628565, 5709918, 6185054, 6520926, 7782494, 8052830, 8504057, 22200331, 23093273, 25174432, 14327864, 16376019, 18809595, 3425018, 5226867, 6390095, 8504060, 9314739, 18809549, 14328574, 16375902, 3424409, 3686735, 8504063, 3424424, 8504063, 3424409, 8504063, 26148882, 28016658, 29401186, 18784281, 18809603, 19603484, 13475901]
private def flatEdges_24 : Array Nat := #[14213181, 14328580, 16375902, 16465981, 16515166, 16539709, 18809338, 3424409, 4726897, 8479337, 8504069, 9421228, 25174114, 29360146, 18530329, 18767897, 18809607, 12746846, 13475934, 13721694, 14213214, 14270558, 14328584, 16490590, 16539742, 18809501, 4727426, 8430185, 8504073, 8692329, 9314921, 9421417, 9437801, 25174301, 14327902, 18809611, 8504076, 18735129, 18809607, 18997273, 19505177, 19603481, 19619865, 22634521, 25174742, 13475934, 13910110, 14213214, 14286942, 14328590, 16506974, 16539742, 18809615, 4727119, 8233577, 8462953, 8504080, 14327902, 18809615, 8504082, 4915294, 5226590, 5570654, 5226590, 5529694, 5709918, 5226590, 8503982, 18530863, 9912338, 18809391, 18808853, 20857391, 20496402, 4727575, 4915848, 5087880, 5227288, 5710472, 7783048, 8053384, 8504089, 18809626, 5529694, 4726878, 5226590, 5529694, 7602270, 4563038, 4726878, 5226590, 5709918, 22200853, 18809632, 5226590, 8504097, 20856857, 25174034, 8504099, 25174186, 5226590, 18809637, 5709918, 7413854, 8503390, 7446622, 8503390, 25591826, 30269441, 21897241, 25174826, 8503390, 12492894, 14327902, 18809643, 5226590, 8503390, 9584734, 10027102, 18809145, 7913566, 8503390, 20422674, 20521493, 25174114, 25346066, 25468946, 25731090]
private def flatEdges_25 : Array Nat := #[25862162, 26132498, 26804242, 26968082, 28180498, 29360146, 18440217, 18530329, 18809647, 18997273, 19152921, 19210265, 19316761, 19505177, 20725785, 20856899, 21831705, 24027161, 25174198, 4726853, 4915294, 5087502, 5226590, 7364702, 7856222, 8183877, 8233054, 8504112, 8691806, 8962142, 9314398, 10027102, 11346014, 13475909, 14327877, 14925918, 16891998, 17047646, 17465709, 18530670, 18809200, 20857145, 18472985, 18808857, 19619865, 20856857, 25174141, 30269730, 25174835, 5087326, 8233778, 8503566, 18809652, 8265822, 8503390, 8503476, 8413278, 8503390, 8503524, 18809145, 8462430, 8503390, 8478814, 8503390, 30269441, 30310401, 30326785, 30392321, 30416897, 30507009, 30572545, 30932993, 31121409, 31490049, 20422674, 25133074, 25149458, 25174844, 25231378, 25247762, 25346066, 25468946, 25731090, 25862162, 26132498, 26804242, 26968082, 28000274, 28180498, 28549138, 29360146, 29401110, 29540370, 30031890, 9642175, 18063485, 18169881, 18202649, 18440217, 18530329, 18563097, 18645017, 18718745, 18767897, 18784281, 18809661, 18898969, 18931737, 18939929, 18956313, 18997423, 19095577, 19152921, 19210265, 19316761, 19505346, 19603481, 19914777, 20725785, 20856899, 21209113, 21831705, 24027161, 25174212, 28106874, 28180677, 18530329, 25174034]
private def flatEdges_26 : Array Nat := #[18530329, 25174194, 30433281, 30539777, 30687233, 30998529, 31105025, 31211521, 31473665, 31531009, 31686657, 31752193, 31858689, 25591826, 25894930, 26402834, 27541522, 28205074, 28221458, 29401106, 30270273, 18808857, 19587097, 19619865, 19996697, 20545561, 20824089, 20922393, 22347801, 22634521, 24256537, 24354841, 24895513, 24944665, 25174850, 30433281, 30490625, 30556161, 30621697, 30654465, 30670849, 30687233, 30760961, 31670273, 31137793, 31178753, 31268865, 31490049, 25460754, 26279954, 26361874, 26435602, 27893778, 28090386, 29163538, 29270034, 29909010, 30270276, 30433590, 30688069, 31490391, 19488793, 20529177, 20824089, 22265881, 23871513, 24256569, 24510489, 24813593, 25133351, 25174854, 25862439, 28180775, 29360423, 26280118, 28107047, 28221618, 4915294, 5087502, 5226590, 5709918, 6438981, 7225560, 7233630, 7241822, 7348458, 7365177, 7413854, 7446622, 7454814, 7463006, 7782494, 7856222, 7913566, 7921758, 8052830, 8093790, 8183877, 8233527, 8265822, 8274014, 8339550, 8413278, 8462430, 8478814, 8504126, 8593502, 8626270, 8650846, 8691913, 8740958, 8798302, 8814686, 8962142, 9068638, 9314515, 9420894, 9437253, 9470046, 9535582, 9584734, 9822302, 9838686, 9912389, 9970495, 10010718, 10027102, 10600542]
private def flatEdges_27 : Array Nat := #[10633285, 10969182, 11231301, 11255877, 11346014, 12345413, 13475909, 13721669, 14327877, 14925918, 16539717, 16891998, 17047646, 17465438, 17555525, 17719390, 17973317, 18014277, 18120798, 18473792, 18531139, 18645305, 18719033, 18768185, 18809671, 18899257, 18997561, 19505465, 19620143, 20857145, 20922671, 25174856, 5226590, 7225438, 8503390, 9093214, 9437278, 18809145, 26402834, 30269734, 23896089, 25174859, 5226590, 8503390, 18809676, 29401106, 30269441, 22077465, 25174862, 8503390, 14327902, 18382942, 18809679, 8503390, 14327902, 14680158, 18808857, 8503390, 8593502, 8503497, 8691806, 18809145, 18808857, 25174034, 30687233, 30998529, 31211521, 31531009, 31752193, 25280530, 25591826, 25927698, 26402834, 27541522, 27607058, 28221458, 29401106, 30270293, 19021849, 19619865, 19996697, 20062233, 20537369, 20971545, 22634521, 22732825, 23625753, 24354841, 24895513, 25174870, 5062750, 6471774, 7225438, 8183902, 8503390, 8716382, 9437278, 9913172, 10584158, 10633310, 11255902, 11305054, 12345438, 12402782, 13475934, 14327902, 14540894, 14901342, 16539742, 16605278, 17555550, 17571934, 18014302, 18473054, 18809687, 8503390, 8650846, 30687233, 31670273, 30270298, 25174875, 8503497, 8626270, 8691913, 18809692, 5087326, 5226849, 8503649]
private def flatEdges_28 : Array Nat := #[18809204, 18808857, 22388761, 25174034, 30433281, 30687233, 30998529, 31211521, 31531009, 31752193, 25591826, 26017810, 26402834, 27435026, 27541522, 28221458, 28893202, 29401106, 30270304, 19619865, 19996697, 20504601, 20856857, 21282841, 22200345, 22388761, 22634521, 23126041, 24354841, 24854553, 24895513, 25174881, 24354841, 25174141, 5226590, 6553694, 7225438, 8184078, 8233054, 8504114, 9437278, 9913172, 10633310, 10682462, 11223134, 11255902, 12304478, 12345438, 13476658, 13910110, 14328626, 14925918, 15024222, 16375902, 16539742, 17465438, 17555550, 18014302, 18473823, 18809698, 19620191, 20857183, 22389603, 25174141, 5226590, 8503531, 18809277, 31531009, 30270310, 22536217, 25174887, 8503390, 14082142, 14327902, 18809704, 31752193, 30270314, 22593561, 25174891, 8503390, 14213214, 14327902, 18809708, 25174114, 26001426, 28180498, 29360146, 18530329, 18809710, 18997273, 19505177, 20856857, 25174198, 18808889, 25174213, 30556161, 30687233, 30270321, 18808857, 22347801, 22634521, 25174898, 25174034, 30269442, 30359553, 30433281, 30466049, 30474241, 30498817, 30523393, 30539777, 30547969, 30556161, 30588929, 30638081, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31014913, 31105025, 31137793, 31178753, 31211521, 31268865]
private def flatEdges_29 : Array Nat := #[31318017, 31334401, 31350785, 31375361, 31399937, 31473665, 31481857, 31490049, 31531009, 31629313, 31653889, 31686657, 31727617, 31735809, 31752193, 31825921, 31842305, 31858689, 31883265, 31891457, 31907841, 25280530, 25485330, 25550866, 25591826, 25673746, 25681938, 25714706, 25722898, 25755666, 25894930, 25960466, 25976850, 26001426, 26026002, 26042386, 26148882, 26263570, 26279954, 26370066, 26402834, 26443794, 26517522, 26566674, 26673170, 26705938, 26812434, 26976274, 27090962, 27213842, 27435026, 27541522, 27680786, 27729938, 27942930, 28016658, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28442642, 28459026, 28581906, 28598290, 28753938, 28794898, 28860434, 28934162, 28950546, 29212690, 29245458, 29253650, 29302802, 29360146, 29401106, 29450258, 29810706, 29835282, 29892626, 29966354, 30056466, 30236690, 30270325, 31490049, 31531010, 18997273, 19021849, 19161113, 19226649, 19333145, 19415065, 19472409, 19505177, 19562521, 19619865, 19677209, 19726361, 19775513, 19816473, 19947545, 19996697, 20062233, 20119577, 20217881, 20267033, 20373529, 20406297, 20430873, 20488217, 20496409, 20512793, 20545561, 20561945, 20570137, 20586521, 20611097, 20684825, 20733977, 20791321, 20824089, 20856857, 20922393, 21069849, 21258265, 21266457]
private def flatEdges_30 : Array Nat := #[21291033, 21299225, 21348377, 21446681, 21610521, 21733401, 21848089, 22003737, 22020121, 22200345, 22265881, 22315033, 22347801, 22388761, 22454297, 22470681, 22552601, 22635374, 22708249, 22732825, 22839321, 22863897, 23019545, 23060505, 23093273, 23199769, 23216153, 23568409, 23691289, 23830553, 23896089, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 24592409, 24608793, 24756249, 24805401, 24813593, 24846361, 24862745, 24887321, 24896372, 24911897, 24928281, 24944665, 25010201, 25042969, 25075737, 25092121, 25174902, 26001426, 26026106, 28180498, 28221562, 29360146, 29401210, 22634521, 25174034, 28221458, 30269482, 25174905, 22634521, 24281113, 25174198, 28106770, 28221637, 5365854, 5374046, 5529694, 5709918, 5955678, 6070366, 6144094, 6234206, 6299742, 6439006, 6504542, 6520926, 6537310, 6570078, 6586462, 6733918, 7176286, 7225438, 7274590, 7364702, 7405662, 7602270, 7782494, 7856222, 7880798, 8183902, 8233054, 8314974, 8339550, 8364126, 8429662, 8504175, 8691806, 8716382, 8986718, 9093214, 9142366, 9183326, 9298014, 9314398, 9388126, 9437278, 9478238, 9535582, 9609310, 9666654, 9863262, 9913172, 9977950, 10027102, 10133598, 10182750, 10248286, 10362974, 10461278, 10494046, 10575966, 10584158]
private def flatEdges_31 : Array Nat := #[10633310, 10682462, 10788958, 10821726, 10985566, 11092062, 11141214, 11223134, 11255902, 11362398, 11419742, 11526238, 11608158, 11690078, 12009566, 12083294, 12304478, 12345438, 12361822, 12394590, 12492894, 12746846, 12861534, 13107294, 13336670, 13475934, 13721694, 13910110, 14082142, 14213214, 14328687, 14360670, 14418014, 14803038, 14901342, 14917726, 14934110, 14958686, 15024222, 15220830, 15573086, 15695966, 15974494, 16089182, 16212062, 16375902, 16539742, 16679006, 16728158, 16908382, 16990302, 17072222, 17219678, 17457246, 17465438, 17481822, 17555550, 17768542, 17915998, 17965150, 18014356, 18063454, 18137182, 18161758, 18292830, 18382942, 18399326, 18473840, 18531187, 18620510, 18669662, 18735198, 18809719, 18998136, 19506040, 19620730, 20374395, 20857720, 20922725, 22635388, 24895802, 25174909, 18997273, 22634521, 22708249, 25174034, 22708249, 25174034, 8503495, 14328007, 14803038, 18809727, 18998144, 19021849, 22634521, 22732825, 25174034, 8503390, 14327902, 14901342, 18809730, 8503390, 8691806, 14327902, 18809720, 8503390, 14327902, 18809720, 8503390, 8798302, 18809086, 21119001, 8504199, 17719390, 18809145, 8233054, 8503390, 8503507, 9314398, 18809145, 7225438, 8503390, 9437278, 17465438, 17760350, 18809145, 25174114, 26189842]
private def flatEdges_32 : Array Nat := #[28180498, 29360146, 18530329, 18809740, 18997273, 19505177, 21119001, 25174198, 30433281, 30638081, 30687233, 31686657, 26279954, 30270350, 24256537, 24944665, 25174927, 5709918, 7225438, 7274590, 7364702, 7405662, 7602270, 7856222, 8052830, 8233054, 8429662, 8504205, 8691806, 8986718, 9093214, 9183326, 9314398, 9437278, 9478238, 10027102, 14327877, 16539717, 17465438, 17719390, 18530670, 18809744, 19415065, 21610521, 22929433, 25174034, 8503390, 14327902, 16539742, 18014302, 18809746, 8503390, 14327902, 14901342, 16539742, 16605278, 18808857, 8503390, 8691806, 5709918, 8503390, 23052313, 25174034, 8503390, 14327902, 16089182, 16539742, 18809751, 19505177, 22634521, 23060505, 25174034, 23060505, 25174034, 8503957, 14328469, 16212062, 18809753, 19506074, 19619865, 22388761, 23126041, 25174034, 8503390, 13475934, 14327902, 16375902, 18809756, 30629889, 30687233, 30998529, 31211521, 31399937, 31531009, 31629313, 31727617, 31735809, 31752193, 25591826, 26255378, 26402834, 27541522, 28221458, 28934162, 29401106, 29810706, 30056466, 30236690, 30270366, 19333145, 19472409, 19619865, 19996697, 20471833, 20922393, 21143577, 21258265, 21291033, 21299225, 22200345, 22634521, 22839321, 23019545, 23199769, 24354841, 24559641, 24862745, 24887321]
private def flatEdges_33 : Array Nat := #[24895513, 25174943, 6439006, 6570078, 7225438, 8183902, 8503390, 9437278, 9666654, 9913172, 10494046, 10633310, 11255902, 11419742, 11526238, 12345438, 12394590, 13475934, 14327902, 15024222, 15220830, 15335518, 16089182, 16539742, 16679006, 17555550, 17768542, 18014302, 18063454, 18473054, 18809760, 19620730, 14327902, 18809723, 8503390, 9068638, 18809085, 21045273, 8504228, 8962142, 9314398, 17465438, 18809145, 8503507, 8962142, 9314515, 18809145, 8503390, 9420894, 25133074, 25174114, 27025426, 28180498, 29360146, 18530329, 18718745, 18809768, 18997273, 19505177, 21045273, 25174198, 24256537, 25174383, 7364702, 7856222, 8233054, 8504233, 8626270, 8691806, 8962142, 9314398, 9437253, 10027102, 14327877, 17465438, 18530670, 18809770, 8503390, 9314398, 14327902, 18809720, 25174859, 8503390, 18809773, 18809087, 21209113, 8504239, 9314398, 18809145, 8503390, 9314398, 18809145, 8503661, 17465438, 18809145, 25174114, 25862162, 28180498, 29360146, 29540370, 18530329, 18809779, 18997273, 19505177, 20856857, 21209113, 25174198, 7364702, 7856222, 8052830, 8233054, 8504244, 8691806, 9314398, 10027102, 14327877, 17465438, 18530670, 18809770, 26026002, 26402834, 30269732, 25174966, 8503390, 18809783, 8503957, 8503390, 9822302]
private def flatEdges_34 : Array Nat := #[8503495, 8233054, 8503999, 8691806, 8765534, 8798302, 9314398, 9568350, 9822302, 18809537, 18530329, 18808857, 8504253, 9642175, 18808889, 7913566, 8504255, 18809156, 21446681, 25174228, 26403066, 7782494, 8052830, 8503389, 13033566, 18809793, 25894930, 27050002, 14327990, 18809795, 26403101, 8504260, 18809797, 25894930, 28581906, 20922393, 25174983, 7602270, 7782494, 12009566, 12746846, 13295710, 18809800, 18169881, 18530329, 14328778, 12492894, 13140062, 13475934, 14327980, 16539742, 18809501, 18202649, 18809026, 19505177, 12574814, 13475934, 14328781, 16212062, 16539742, 18809501, 8503686, 18809158, 8503530, 18809148, 26402834, 27934738, 30269734, 25174993, 26403066, 8503524, 17465438, 18809810, 18530329, 18809013, 18997273, 19505177, 24109081, 25174198, 27541522, 30269723, 18808857, 25174997, 30433281, 30588929, 30687233, 31858689, 25485330, 26148882, 26279954, 26402834, 26443794, 27893778, 30270423, 23896089, 24256537, 25175000, 7782494, 7856222, 8052830, 8233054, 8364126, 8504276, 8691806, 9314398, 10027102, 14327877, 17072222, 17465438, 18137182, 18531286, 18809817, 27541522, 28016658, 28663826, 30269441, 25175003, 8503390, 14327902, 15573086, 18809820, 25280530, 27541522, 27607058, 30269441, 25175006, 8503390, 14327902]
private def flatEdges_35 : Array Nat := #[14901342, 18809823, 7782494, 8503390, 27090962, 27541522, 28786706, 30269441, 25175010, 8503390, 14327902, 18809827, 27213842, 28106770, 28794898, 30269441, 22634521, 24895513, 25175013, 28794898, 30269441, 28107751, 8503530, 14328042, 18809830, 24895802, 25175016, 27435026, 28221458, 28893202, 30269441, 22388761, 25175018, 8503390, 13475934, 14327902, 18809835, 30662657, 30687233, 30998529, 31211521, 31399937, 31531009, 31752193, 31825921, 31883265, 31891457, 25485330, 25591826, 25894930, 26026002, 26402834, 27090962, 27541522, 27680786, 27942930, 28074002, 28221458, 28581906, 28753938, 28934162, 29212690, 29245458, 29401106, 29810706, 30056466, 30236690, 30270445, 19619865, 19996697, 20144153, 20922393, 21291033, 22200345, 22634521, 23199769, 24043545, 24133657, 24354841, 24756249, 24862745, 24895513, 25175022, 28221562, 25174141, 28221637, 8183902, 8503390, 9289822, 9437278, 9913172, 10633310, 11255902, 12345438, 13107294, 13475934, 14327902, 15024222, 16539742, 17219678, 17334366, 17555550, 18014356, 18292830, 18473054, 18809839, 19620848, 25175025, 25894930, 29564946, 20922393, 25175027, 8052830, 12009566, 12746846, 13451358, 18809844, 14327877, 9642663, 13475934, 14328043, 16539742, 18809512, 8052830, 8503390, 27435026, 29401106, 29786130]
private def flatEdges_36 : Array Nat := #[30269441, 25175033, 8503390, 13475934, 14327902, 16375902, 18809850, 30679041, 30687233, 30998529, 31211521, 31531009, 31629313, 31752193, 31825921, 31907841, 31916033, 25591826, 25894930, 26148882, 26214418, 26402834, 27090962, 27541522, 27852818, 27942930, 28221458, 28934162, 29253650, 29401106, 29564946, 29622290, 29810706, 29966354, 29982738, 30056466, 30236690, 30270460, 19619865, 19996697, 20070425, 22634521, 23199769, 24231961, 24354841, 24895513, 25175037, 29401210, 8183902, 8503390, 9183326, 9248862, 9437278, 9913172, 10494046, 10633310, 11255902, 11526238, 12345438, 12394590, 13336670, 13475934, 14327902, 15220830, 16089182, 16539742, 17219678, 17416286, 17555550, 17678430, 17768542, 18014302, 18292830, 18382942, 18448478, 18473054, 18809854, 27541522, 28221458, 28934162, 29401106, 29810706, 30056466, 30236690, 30269441, 19619865, 22634521, 23199769, 25175040, 8503390, 14327902, 16539742, 18809857, 23446037, 25862162, 26001426, 26189842, 18809859, 20856899, 21119001, 24109081, 18472973, 18530329, 22347801, 22634521, 25174301, 22265881, 25862439, 8504324, 13475909, 13721669, 14328837, 14925918, 16539717, 18531334, 18809863, 20857145, 14327828, 20856857, 20922393, 18472985, 18808857, 19619865, 25174141, 25149458, 25174133, 26140690, 28180498]
private def flatEdges_37 : Array Nat := #[29360146, 28074002, 28106770, 28180498, 28221458, 30056466, 31211521, 30270477, 18161689, 18473017, 18530329, 18620441, 18669593, 18735129, 18809867, 18997273, 19021849, 19226649, 19316761, 19333145, 19472409, 19505177, 19562521, 19619865, 20856857, 20922393, 21848089, 24027161, 24043545, 25175052, 28181518, 28221562, 25878546, 25894930, 27090962, 27213842, 27295762, 27320338, 27435026, 27500562, 27541522, 28934162, 29810706, 20856857, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 23617561, 25175056, 22634521, 23199769, 25174301, 25175054, 24281113, 24354841, 25174141, 27541629, 28222036, 8504329, 11952222, 12009566, 12492894, 12730462, 12746846, 13476874, 13590622, 13721694, 13911050, 14049374, 14082142, 14196830, 14213214, 14286942, 14328847, 14573662, 14803038, 14901342, 15024222, 15155294, 15220830, 15573086, 16089182, 16212062, 16293982, 16318558, 16375902, 16441438, 16540682, 17154142, 17219678, 18473640, 18809873, 19620882, 20857875, 20923411, 22635540, 25175061, 18563097, 18809007, 18997273, 13475934, 13631582, 14328855, 14803038, 16539742, 18809501, 20922393, 22200345, 22634521, 23199769, 25174742, 13475934, 13910110, 14327902, 15024222, 16539742, 18809881, 25133074, 18530329, 18718745, 18809883, 14328860, 14328009]
private def flatEdges_38 : Array Nat := #[25149458, 25174034, 18669593, 18809887, 25174141, 13475934, 13910110, 14082142, 14196830, 14328864, 16539742, 18809874, 22634521, 23199769, 14327902, 16539742, 18809890, 18530329, 18767897, 18808878, 8503935, 14328868, 13475934, 13910110, 14213214, 14286942, 14327997, 16539742, 18809615, 25092114, 25174034, 18784281, 18809895, 27541522, 29810706, 22634521, 25175081, 13475934, 14082142, 14213214, 14303326, 14328872, 16539742, 18809898, 25175081, 14327902, 16539742, 18809900, 27025426, 18809902, 21045273, 26075154, 27435026, 18809904, 22315026, 22634514, 27541522, 13476031, 14327999, 16539839, 17866943, 18809906, 18808853, 20856857, 25862162, 13475865, 14327833, 18809365, 16090166, 22200853, 25174700, 13476918, 16090166, 18809912, 13476918, 13476031, 14327999, 18530329, 18808889, 25174114, 26918930, 28180498, 29360146, 18530329, 18809917, 18997273, 19505177, 20856857, 25174198, 18169881, 18530329, 18809534, 18997273, 19505177, 25174198, 18530329, 18767897, 18809013, 18997273, 19505177, 21979161, 25174198, 18169881, 18808857, 26648577, 26689537, 29990913, 30269441, 30326785, 30416897, 30572545, 30932993, 31121409, 31490049, 20349461, 20422674, 20521493, 25133074, 25149458, 25175106, 25247762, 25346066, 25468946, 25731090, 25862162, 26132498, 26771474, 26804242]
private def flatEdges_39 : Array Nat := #[26918930, 26968082, 27025426, 27058194, 28000274, 28073986, 28180498, 29360146, 29401110, 30031890, 25174034, 26968082, 18063485, 18169881, 18202649, 18251801, 18440217, 18472973, 18530329, 18563097, 18645017, 18718745, 18767897, 18784281, 18809923, 18898969, 18939929, 18956313, 18997423, 19095577, 19152921, 19211332, 19234841, 19316761, 19505346, 19603481, 19914777, 20725785, 20856899, 21045273, 21831705, 21856281, 21979161, 22167577, 22388756, 24027161, 25174275, 27435190, 28106874, 28180677, 30269441, 30326785, 25175110, 18809927, 30269441, 30416897, 25175113, 18809930, 30269441, 30572545, 25175116, 18809933, 25133074, 25174114, 28180498, 29360146, 18530329, 18645017, 18718745, 18767897, 18809935, 18898969, 18997273, 19505177, 25174198, 30269441, 31121409, 25175121, 18809938, 25149458, 25174114, 28180498, 29360146, 18530329, 18809940, 18997273, 19210265, 19505177, 20856857, 21831705, 25174198, 28180677, 30269441, 30932993, 31490049, 25175126, 29401110, 18809943, 18997423, 25133074, 25149458, 25175126, 28180498, 29360146, 28106770, 28172306, 18530329, 18718745, 18784281, 18809945, 18997273, 19505177, 21839897, 25175130, 25133074, 25174034, 18530329, 18718745, 18809948, 18809887, 25175126, 25862162, 26804242, 26968082, 28180498, 29360146, 18530329, 18767897]
private def flatEdges_40 : Array Nat := #[18784281, 18809951, 18997273, 19218457, 19505177, 19603481, 25174198, 28106874, 18530329, 18767897, 18808857, 28205074, 28221462, 28106770, 28221458, 25133074, 25174133, 28008466, 28180498, 29360146, 25149458, 25092114, 25174034, 28180498, 30105601, 30244865, 30269441, 30310401, 30326785, 30392321, 30416897, 30425089, 30507009, 30572545, 30580737, 30613505, 30720001, 30801921, 30875649, 30932993, 31047681, 31121409, 31129601, 31162369, 31244289, 31342593, 31416321, 31490049, 31506433, 31637505, 20422674, 24911894, 24944662, 25042966, 25116690, 25133154, 25141266, 25149538, 25157650, 25165842, 25175143, 25182226, 25190418, 25231378, 25248838, 25313298, 25346066, 25468946, 25477138, 25485342, 25518098, 25551095, 25731090, 25862162, 26001426, 26132498, 26140690, 26148886, 26189842, 26222610, 26468370, 26599442, 26632210, 26771474, 26804242, 26837010, 26918930, 26968082, 26976278, 27025426, 27058194, 27779090, 28000274, 28008466, 28016662, 28024850, 28041234, 28057618, 28180578, 28196882, 28303378, 28549138, 28590098, 28712978, 29057042, 29114386, 29360226, 29376530, 29401110, 29540370, 29581330, 29851666, 30031890, 25175126, 30269441, 30572545, 31490049, 25175146, 25149458, 25174516, 26148882, 28180498, 29360146, 29401110, 25174034, 26968082, 29360146, 25174034]
private def flatEdges_41 : Array Nat := #[26132498, 29360146, 25174114, 26132498, 26968082, 28000274, 28180498, 29360146, 30031890, 25174046, 28106770, 28172306, 28221458, 28082194, 28106850, 28123154, 28131346, 28147730, 28172386, 28221470, 28532754, 28704786, 29106194, 29999122, 28180498, 29360146, 30269442, 31531010, 30269442, 31531010, 31703041, 30270581, 30433282, 17793215, 17973301, 18015330, 18064483, 18137108, 18153497, 18169881, 18178073, 18194457, 18202818, 18243609, 18251801, 18317337, 18325529, 18382868, 18440217, 18513945, 18531428, 18538521, 18554905, 18563247, 18571289, 18587673, 18595865, 18628633, 18636825, 18645017, 18653209, 18670693, 18702511, 18710553, 18719836, 18726937, 18735150, 18759705, 18767929, 18776089, 18785382, 18792473, 18800665, 18809960, 18817049, 18825241, 18841625, 18858009, 18866201, 18874393, 18882585, 18890777, 18898969, 18907161, 18931737, 18941033, 18957419, 18972697, 18989081, 18998380, 19054617, 19062809, 19079193, 19087385, 19095577, 19103769, 19120153, 19152921, 19211373, 19218457, 19234841, 19317870, 19324953, 19333169, 19341337, 19365913, 19480601, 19506287, 19521561, 19529753, 19546137, 19595389, 19604231, 19619889, 19701785, 19718169, 19783805, 19898393, 19906585, 19914777, 19922969, 20086809, 20119572, 20324377, 20725785, 20856899, 21045273, 21119001]
private def flatEdges_42 : Array Nat := #[21209113, 21831705, 21839897, 21856281, 21979161, 22167577, 22388756, 22970393, 24027161, 24035353, 24044656, 24051737, 24109081, 24199193, 24281108, 24453145, 24682521, 25150577, 25175154, 26370230, 27435190, 28107891, 28173428, 28180785, 28222582, 29360360, 29999226, 30032069, 25175110, 25247762, 18809976, 18809963, 18956313, 18997273, 30269441, 31121409, 31490049, 25175163, 18809980, 18997273, 18530329, 18808857, 18898969, 25174516, 28180498, 29360146, 29401110, 18530329, 18563097, 18809983, 18939929, 18956313, 18997423, 19505177, 25174198, 25174034, 25468946, 28180498, 18809985, 25174133, 25247762, 25468946, 28180498, 29360146, 18530329, 18645017, 18809987, 18997273, 19505177, 25174198, 18809966, 19316761, 19505177, 30269441, 30326785, 30572545, 31490049, 25175174, 25247762, 26132498, 28180498, 29360146, 18530329, 18809991, 18956313, 18997273, 19316761, 19505177, 25174198, 25174034, 28000274, 28180498, 29360146, 18809993, 19505177, 30269441, 30326785, 31121409, 31490049, 25175179, 25247762, 28000274, 28180498, 29360146, 18530329, 18809996, 18997273, 19505177, 25174198, 18808857, 19095577, 25550849, 28073985, 30269441, 30588929, 31490049, 25175183, 26189842, 28041234, 28180498, 29360146, 18530329, 18810000, 18997273, 19505177, 21119001, 21831705, 25174198]
private def flatEdges_43 : Array Nat := #[25174114, 26132498, 26968082, 28000274, 28180498, 29360146, 18202649, 18530329, 18810002, 18997273, 19210265, 19316761, 19505346, 25174198, 25174114, 25862162, 26804242, 26968082, 28180498, 29360146, 18530329, 18810004, 18997273, 19210265, 19505177, 20856857, 21831705, 21856281, 25174198, 18809607, 19603481, 30105601, 30269441, 30326785, 30416897, 30572545, 30932993, 31121409, 31490049, 25133074, 25141266, 25149458, 25157650, 25175191, 25247762, 25468946, 25862162, 26132498, 26189842, 26804242, 26968082, 28000274, 28041234, 28180498, 29360146, 29401110, 30031890, 18063485, 18169881, 18202649, 18530329, 18563097, 18645017, 18718745, 18726937, 18767897, 18784281, 18792473, 18810008, 18898969, 18939929, 18956313, 18997423, 19095577, 19210265, 19316761, 19505346, 19603481, 19914777, 20856857, 21119001, 21831705, 24027161, 25174275, 28106874, 28180677, 18808857, 24027161, 25174198, 30269441, 30416897, 30572545, 31490049, 25175195, 28180498, 29360146, 18530329, 18810012, 18956313, 18997273, 19505177, 24027161, 25174198, 18808853, 20856857, 25895037, 27435133, 18808959, 21659773, 22634621, 23199869, 27541629, 28222036, 20922393, 22003737, 21897241, 22388761, 21774361, 22634521, 25174301, 21790745, 22634521, 25174301, 27435133, 22388761, 29622273, 25175206, 25862162]
private def flatEdges_44 : Array Nat := #[18810023, 20856857, 22388793, 23052313, 25174277, 25894930, 27090962, 27164690, 27213842, 27246610, 27435026, 27484178, 27541522, 28885010, 28934162, 29810706, 20824089, 20922393, 21528601, 21610521, 22200345, 22216729, 22265881, 22315033, 22347801, 22388761, 22454297, 22634521, 23117849, 23199769, 23568409, 25175209, 22364185, 22634521, 25174301, 22315033, 22347801, 22634521, 25174301, 22388761, 22536217, 22519833, 22634521, 25174301, 22388761, 22593561, 22585369, 22634521, 25174301, 22618137, 22634521, 25175081, 25174114, 25862162, 28180498, 28549138, 29360146, 30269441, 30416897, 31121409, 31490049, 25175219, 28180498, 29360146, 29253633, 30269441, 30433281, 31490049, 24895490, 25175221, 26001426, 28180498, 28590098, 29360146, 25174114, 25468946, 26804242, 28000274, 28180498, 29360146, 30105601, 30269441, 30326785, 30416897, 30572545, 30932993, 31121409, 31342593, 31490049, 25133074, 25149458, 25157650, 25175224, 25247762, 25468946, 25862162, 26001426, 26132498, 26804242, 26968082, 28000274, 28180498, 28590098, 29360146, 29401110, 30031890, 30269441, 31531009, 24896021, 25175226, 25174034, 30031890, 25149458, 25157650, 25174224, 28180498, 29360146, 30031890, 30269441, 31268865, 25175230, 26918930, 25862162, 27435026, 28860434, 29736978, 25436178, 27435026]
private def flatEdges_45 : Array Nat := #[27435026, 27516946, 27410450, 27541522, 27426834, 27541522, 30269441, 30638081, 31490049, 30269441, 31752193, 30236673, 30269441, 25296914, 25362450, 25378834, 25387026, 25395218, 25403410, 25411602, 25419794, 25427986, 25436178, 25444370, 25534482, 25542674, 25772050, 25780242, 25788434, 25796626, 25804818, 25821202, 25829394, 25837586, 25845778, 25853970, 25862162, 25878546, 25886738, 25895010, 25903122, 25919506, 25927698, 25935890, 25944082, 25952274, 25960466, 25976850, 26001426, 26009618, 26017810, 26026002, 26050578, 26058770, 26066962, 26075154, 26083346, 26091538, 26099730, 26107922, 26165266, 26173458, 26189842, 26198034, 26206226, 26214418, 26255378, 26484754, 26820626, 26828818, 26869778, 26877970, 26894354, 26902546, 26910738, 26918930, 26927122, 26935314, 26943506, 26984466, 26992658, 27000850, 27009042, 27017234, 27025426, 27033618, 27041810, 27050002, 27082770, 27092166, 27099154, 27107346, 27115538, 27123730, 27131922, 27140114, 27148306, 27156498, 27164690, 27172882, 27181074, 27189266, 27197458, 27205650, 27213922, 27222034, 27230226, 27238418, 27246610, 27254802, 27262994, 27271186, 27279378, 27287570, 27295762, 27303954, 27312146, 27320338, 27328530, 27336722, 27344914, 27353106, 27361298, 27369570, 27377682, 27385954, 27394066, 27402258]
private def flatEdges_46 : Array Nat := #[27410450, 27418642, 27426834, 27435106, 27443218, 27451410, 27459602, 27467794, 27475986, 27484178, 27492370, 27500562, 27508754, 27516946, 27525138, 27533330, 27542679, 27549714, 27557906, 27566098, 27574290, 27582482, 27590674, 27598866, 27607058, 27615250, 27623442, 27631634, 27639826, 27648018, 27656210, 27664402, 27672594, 27680786, 27688978, 27697170, 27754514, 27795474, 27803666, 27811858, 27820050, 27828242, 27836434, 27844626, 27852818, 27877394, 27959314, 28221544, 28237842, 28246034, 28483602, 28491794, 28508178, 28532754, 28540946, 28549138, 28557330, 28573714, 28581906, 28606482, 28614674, 28622866, 28631058, 28639250, 28647442, 28655634, 28663826, 28672018, 28688402, 28696594, 28745746, 28755143, 28762130, 28770322, 28778514, 28786706, 28794898, 28803090, 28811282, 28819474, 28827666, 28835858, 28844050, 28852242, 28860434, 28868626, 28876818, 28885010, 28893202, 28901394, 28909586, 28917778, 28925970, 28934352, 28942354, 28958738, 28966930, 28975122, 28983314, 28991506, 28999698, 29007890, 29016082, 29024274, 29032466, 29040658, 29081618, 29147154, 29229074, 29237266, 29401192, 29417490, 29499410, 29507602, 29523986, 29532178, 29540370, 29548562, 29556754, 29564946, 29614098, 29622290, 29630482, 29638674, 29646866, 29655058, 29663250, 29679634]
private def flatEdges_47 : Array Nat := #[29696018, 29704210, 29712402, 29720594, 29728786, 29736978, 29745170, 29753362, 29761554, 29769746, 29777938, 29786130, 29794322, 29802514, 29810896, 29818898, 29827090, 29892626, 29974546, 30056552, 30097426, 30106824, 30113810, 30122002, 30130194, 30146578, 30154770, 30162962, 30171154, 30179346, 30187538, 30195730, 30203922, 30212114, 30220306, 30228498, 30236690, 27541522, 27574290, 27541522, 27664402, 25862162, 30269442, 30539777, 30687233, 30998529, 31211521, 31531009, 31752193, 25894930, 26263570, 26370066, 26402834, 27090962, 27435026, 27541522, 28221458, 28573714, 29401106, 29556754, 30270669, 26370066, 26673170, 27435026, 28016658, 28180498, 28344338, 28450834, 29360146, 30269442, 31531010, 27541522, 27836434, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 27435026, 27541522, 27090962, 27435026, 27541522, 28180498, 29360146, 28016658, 28074002, 28106770, 28180498, 28221458, 29212690, 29253650, 29302802, 29360146, 29401106, 29966354, 30056466, 28000274, 28180498, 29188114, 29360146, 29401110, 29941778, 30031890, 28647442, 28557330, 28753938, 28770322, 28860434, 28868626, 28934162, 29810706, 30220306, 29548562, 29622290, 29638674, 29736978, 29745170, 29810706, 30203922, 29736978, 29810710, 30187538, 19038233, 19185689, 19251225, 19259417]
private def flatEdges_48 : Array Nat := #[19267609, 19275801, 19283993, 19292185, 19473069, 19620089, 19636249, 19644441, 19742745, 19750937, 19775738, 19800349, 19882009, 19996693, 20062229, 20168729, 20545557, 20553749, 20619289, 20627481, 20635673, 20652057, 20660249, 20668441, 20684825, 20693017, 20701209, 20709401, 20717593, 20758553, 20774937, 20783129, 20791703, 20815929, 20824089, 20840473, 20856899, 20865049, 20873241, 20889625, 20897817, 20906009, 20914201, 20923570, 20938777, 20946969, 20963353, 20971545, 20987929, 20996121, 21004313, 21028889, 21045273, 21053465, 21061657, 21069849, 21078041, 21086233, 21102617, 21119001, 21127193, 21135385, 21143577, 21159961, 21168153, 21184537, 21209113, 21217305, 21225497, 21233689, 21250073, 21258265, 21307417, 21315609, 21323801, 21331993, 21340185, 21348377, 21356569, 21364761, 21372953, 21381145, 21397529, 21405721, 21422105, 21438489, 21446681, 21454873, 21463065, 21471257, 21487641, 21495833, 21504025, 21512217, 21520441, 21528601, 21536793, 21544985, 21553177, 21561369, 21569561, 21577753, 21585945, 21594137, 21602329, 21611700, 21618713, 21626905, 21635097, 21643289, 21651481, 21659673, 21667865, 21676057, 21684249, 21692441, 21700633, 21708825, 21717017, 21725209, 21733401, 21741593, 21749785, 21757977, 21766169, 21774361, 21782553, 21790745]
private def flatEdges_49 : Array Nat := #[21798937, 21807129, 21872665, 21880857, 21889049, 21897241, 21905433, 21913625, 21921817, 21930009, 21938201, 21962777, 21979161, 21987353, 21995545, 22003737, 22011929, 22028313, 22036505, 22044697, 22052889, 22061081, 22069442, 22077465, 22085657, 22093849, 22102041, 22110233, 22118425, 22126617, 22134809, 22151193, 22159385, 22192153, 22201526, 22208537, 22216729, 22224921, 22233113, 22241305, 22249497, 22257689, 22265881, 22274073, 22282265, 22290457, 22298649, 22306841, 22316215, 22323225, 22331417, 22339609, 22347801, 22355993, 22364185, 22372377, 22380569, 22389908, 22396953, 22405145, 22413337, 22421529, 22429721, 22437913, 22446105, 22454297, 22462639, 22470681, 22479023, 22487065, 22495257, 22503449, 22511641, 22519833, 22528175, 22536217, 22544409, 22552601, 22560825, 22568985, 22577177, 22585369, 22593561, 22601753, 22609945, 22618137, 22626329, 22635705, 22642713, 22650905, 22659097, 22667289, 22675481, 22683673, 22691865, 22700057, 22708399, 22716441, 22724633, 22732825, 22741017, 22749209, 22757401, 22773785, 22781977, 22790169, 22798361, 22806553, 22814745, 22822937, 22831129, 22839321, 22847513, 22872089, 22880281, 22888473, 22896665, 22904857, 22913049, 22921241, 22929433, 22937625, 22954009, 22962201, 23011353, 23020731, 23027737, 23037116]
private def flatEdges_50 : Array Nat := #[23044121, 23052313, 23060674, 23068697, 23076889, 23085081, 23093273, 23101497, 23109657, 23117849, 23126041, 23134233, 23142425, 23150617, 23158809, 23167001, 23175193, 23183385, 23191577, 23200957, 23207961, 23232537, 23240729, 23248921, 23257113, 23265305, 23273497, 23281689, 23289881, 23298073, 23306265, 23314457, 23322649, 23330841, 23339033, 23347225, 23355417, 23363609, 23371801, 23379993, 23396377, 23404569, 23412761, 23420953, 23429145, 23437337, 23446719, 23453721, 23461913, 23470105, 23478297, 23486489, 23494681, 23502873, 23511065, 23519257, 23527449, 23535641, 23543833, 23552025, 23560217, 23569086, 23576601, 23584793, 23592985, 23601177, 23609369, 23617561, 23625753, 23633945, 23642137, 23650329, 23658521, 23666713, 23674905, 23683097, 23691289, 23699481, 23707673, 23715865, 23724057, 23732249, 23740441, 23748633, 23756825, 23765017, 23773209, 23781401, 23789593, 23855129, 23937049, 23945241, 23953433, 23961625, 23969817, 23978009, 23986201, 24076313, 24092697, 24109081, 24117273, 24125465, 24133657, 24150041, 24174617, 24231961, 24241344, 24281109, 24355090, 24428569, 24494105, 24616985, 24625177, 24633369, 24641561, 24649753, 24657945, 24666137, 24698905, 24707097, 24715289, 24723481, 24731673, 24739865, 24748057, 24756249, 24764441, 24789017]
private def flatEdges_51 : Array Nat := #[24797209, 24870937, 24879129, 24896705, 24913090, 24944890, 25010426, 25043194, 25093315, 25134276, 25150661, 25175241, 25223453, 25248970, 25280762, 25338921, 25436188, 25470155, 25485562, 25591829, 25706781, 25715414, 25781452, 25788538, 25863374, 25896143, 26001426, 26026106, 26075261, 26133712, 26149114, 26189842, 26214522, 26263802, 26280186, 26371281, 26403112, 26607901, 26616093, 26640669, 26665245, 26674386, 26681594, 26805459, 26812666, 26918930, 26943610, 26969299, 26976506, 27025426, 27050106, 27092180, 27215060, 27436245, 27542742, 28001495, 28181720, 28221700, 28549138, 28582010, 28860444, 28934555, 29361369, 29402330, 29540370, 29565050, 30033115, 22634521, 22659097, 25174301, 22634521, 22667289, 25174301, 25894930, 27090962, 27213842, 27435026, 27541602, 28934162, 29810706, 20922393, 20987929, 21610521, 21659673, 22200345, 22315033, 22388761, 22634671, 22700057, 22708399, 23199769, 23568409, 25175263, 22634521, 22749209, 23568409, 25174301, 22634521, 25174612, 22200345, 22388761, 22634521, 25175251, 25174266, 22634521, 22822937, 25174301, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29745170, 29810706, 30203922, 29745170, 20922393, 21217305, 21610521, 22200345, 22315033, 22388761, 22634690, 23019545, 23035929, 23052313, 23060674]
private def flatEdges_52 : Array Nat := #[23199769, 23568409, 25175270, 27541915, 29361383, 22634521, 23167001, 25174301, 28786706, 28893202, 20856857, 21897241, 22388761, 22593561, 23052313, 25175274, 27435133, 22634521, 23289881, 23412761, 23568409, 25174301, 20922393, 22388761, 22634521, 20856857, 25174213, 25591826, 25862162, 25894930, 26370066, 26402834, 27435026, 27541522, 28221458, 28573714, 29401106, 30270669, 20922393, 21250073, 22200345, 22388761, 22634521, 24240153, 24281113, 24354841, 24895513, 25175279, 25862162, 28106770, 30269744, 22388761, 24281113, 25175281, 27213842, 27435026, 27541522, 22200345, 22388761, 22634521, 25175283, 26263570, 26402834, 30269441, 25175285, 24281113, 25174198, 28180677, 28074002, 28106770, 28180498, 28221458, 29212690, 30056466, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 25175288, 27435133, 28180498, 28221562, 28106770, 28172306, 29171730, 29999122, 24027161, 24281113, 24518681, 25175290, 28106874, 28180677, 24739865, 25174688, 27090962, 27541522, 30269441, 25175293, 28540946, 28753938, 28770322, 28786706, 28794898, 28934162, 29696018, 29810706, 30171154, 28852242, 30130194, 25780552, 25788598, 25895170, 27091126, 27214006, 27295869, 27320502, 27386079, 27435190, 27541763, 28108031, 28173568, 28221701, 28532754, 28582085, 29638888, 29810920]
private def flatEdges_53 : Array Nat := #[30000385, 28106874, 28106874, 28180677, 28795002, 28868805, 8855646, 8872030, 8880222, 8888414, 8896606, 8904798, 8912990, 8921182, 8929374, 9035870, 9052254, 9199710, 9207902, 9224286, 9232478, 9240670, 9248862, 9289822, 9298991, 9388125, 9437448, 9551966, 9560158, 9610289, 9634471, 9643059, 9650270, 9723998, 9732190, 9748574, 9756766, 9764958, 9773150, 9781342, 9789534, 9855070, 9863969, 9913396, 10059870, 10068062, 10100830, 10297963, 10306613, 10313822, 10486839, 10585145, 10633309, 10682461, 10723422, 10765370, 10806330, 10862686, 10870878, 10879070, 10911838, 10961978, 11035707, 11051102, 11084858, 11223133, 11255901, 11329630, 11362784, 11378782, 11427934, 11436126, 11444318, 11452510, 11460702, 11468894, 11551339, 11559531, 11616350, 11624542, 11673694, 11714654, 11731038, 11739230, 11747422, 11755614, 11763806, 11771998, 11780190, 11804766, 11812958, 11829342, 11837534, 11845726, 11853918, 11862110, 11870302, 11878494, 11886686, 11903070, 11911262, 11919752, 11936828, 11952398, 11960414, 11968606, 11976798, 11984990, 11993182, 12001374, 12010558, 12017863, 12025950, 12034142, 12042334, 12050526, 12058718, 12083294, 12091486, 12099678, 12107870, 12116062, 12124821, 12132446, 12140638, 12148830, 12157022, 12165214]
private def flatEdges_54 : Array Nat := #[12173406, 12181598, 12189790, 12197982, 12206174, 12214366, 12222558, 12230750, 12247134, 12255326, 12263518, 12271710, 12279902, 12288094, 12296286, 12304477, 12345437, 12419166, 12427358, 12443742, 12451934, 12460126, 12468318, 12476510, 12484702, 12493887, 12501086, 12509278, 12517470, 12525662, 12533854, 12542046, 12550238, 12558430, 12566622, 12575693, 12583006, 12591198, 12599390, 12615774, 12623966, 12632158, 12648542, 12657043, 12665066, 12673118, 12689502, 12697694, 12705886, 12714078, 12722404, 12730462, 12738654, 12747840, 12755038, 12763230, 12771422, 12779614, 12787806, 12795998, 12804190, 12812382, 12821569, 12828766, 12836958, 12861534, 12869726, 12877918, 12886110, 12894302, 12902494, 12910686, 12918878, 12927070, 12935262, 12943454, 12951646, 12959838, 12968030, 12984414, 12992606, 13000798, 13008990, 13017182, 13025374, 13033566, 13041758, 13049950, 13058142, 13066334, 13115486, 13123678, 13131870, 13140062, 13148254, 13156446, 13172830, 13181022, 13189214, 13197406, 13205598, 13213790, 13221982, 13230174, 13238366, 13246558, 13254750, 13263082, 13271134, 13279467, 13287518, 13295710, 13303902, 13344862, 13353054, 13361246, 13369438, 13377630, 13385822, 13394014, 13402206, 13410398, 13418590, 13426782, 13435434, 13443166, 13451358, 13467742]
private def flatEdges_55 : Array Nat := #[13476933, 13484126, 13492318, 13500510, 13509704, 13516894, 13525086, 13533278, 13541470, 13549662, 13557854, 13566046, 13574238, 13583435, 13591485, 13598814, 13607006, 13615198, 13623390, 13632535, 13639774, 13647966, 13656158, 13665358, 13672542, 13680734, 13688926, 13697118, 13705310, 13713502, 13722704, 13729886, 13738078, 13746270, 13754462, 13762654, 13770846, 13779038, 13787230, 13795422, 13803614, 13811806, 13819998, 13828190, 13836382, 13844574, 13853779, 13860958, 13869150, 13877342, 13885534, 13893726, 13901918, 13911125, 13918302, 13926494, 13934686, 13942878, 13951070, 13959262, 13967454, 13975646, 13983838, 13992030, 14000222, 14008414, 14016606, 14024798, 14032990, 14041182, 14050237, 14058584, 14065758, 14073950, 14083163, 14090334, 14098526, 14106718, 14114910, 14123102, 14131294, 14139486, 14147764, 14155870, 14165085, 14172254, 14180553, 14188638, 14197854, 14205022, 14214240, 14221406, 14229598, 14237790, 14245982, 14254174, 14262366, 14271585, 14278750, 14286942, 14295134, 14303422, 14311518, 14319710, 14328951, 14336094, 14344286, 14352478, 14361721, 14368862, 14377054, 14385246, 14393438, 14401630, 14409822, 14419019, 14426206, 14434398, 14442590, 14450782, 14458974, 14467166, 14475444, 14483550, 14492794, 14499934, 14508126, 14516318]
private def flatEdges_56 : Array Nat := #[14524510, 14532702, 14540894, 14549086, 14557278, 14565470, 14573662, 14581854, 14590046, 14598238, 14606430, 14614622, 14622814, 14632061, 14639198, 14647390, 14655582, 14663774, 14671966, 14680158, 14688350, 14696542, 14704734, 14713982, 14721118, 14729310, 14737502, 14745694, 14754279, 14762078, 14770270, 14778462, 14786654, 14794846, 14804096, 14811230, 14819422, 14827614, 14835806, 14843998, 14852190, 14860382, 14868574, 14876766, 14884958, 14893150, 14901951, 14909534, 14917726, 14926858, 14934110, 14942302, 14950494, 14959746, 14966878, 14975070, 14983262, 14991454, 14999646, 15007838, 15016030, 15025284, 15032519, 15040606, 15048798, 15056990, 15065182, 15073374, 15081566, 15097950, 15106142, 15114334, 15122526, 15130718, 15138910, 15148165, 15155294, 15163486, 15171678, 15179870, 15188062, 15196254, 15204446, 15212638, 15221896, 15229022, 15237214, 15245406, 15253598, 15261790, 15269982, 15278174, 15286366, 15294558, 15302750, 15310942, 15319701, 15327326, 15335518, 15351902, 15360094, 15368286, 15376478, 15384670, 15392862, 15401054, 15409246, 15442014, 15450206, 15458398, 15466590, 15474782, 15484042, 15492029, 15499358, 15508025, 15515742, 15523934, 15532126, 15540318, 15548510, 15556702, 15564894, 15574157, 15581278, 15589470, 15597662, 15605854]
private def flatEdges_57 : Array Nat := #[15614187, 15622343, 15630430, 15638622, 15646814, 15655006, 15663198, 15671390, 15679582, 15687774, 15695966, 15704158, 15712350, 15720542, 15728734, 15736926, 15745118, 15753310, 15761502, 15769694, 15777886, 15786078, 15795342, 15802462, 15810654, 15818846, 15827038, 15835230, 15843422, 15851614, 15859806, 15867998, 15876190, 15884382, 15892574, 15900766, 15908958, 15917150, 15925342, 15933534, 15941726, 15982686, 15990878, 15999070, 16007262, 16015454, 16023646, 16031838, 16040030, 16048222, 16080990, 16090257, 16097374, 16105566, 16113758, 16121950, 16130142, 16138334, 16146526, 16154718, 16163773, 16171102, 16179294, 16187486, 16195678, 16203870, 16213139, 16220254, 16228446, 16236638, 16245693, 16253022, 16261214, 16269406, 16277598, 16285790, 16294457, 16302174, 16310366, 16319125, 16326750, 16334942, 16343134, 16351326, 16359518, 16367796, 16376981, 16384094, 16392286, 16400478, 16408670, 16416862, 16425917, 16433246, 16441438, 16449630, 16458217, 16467094, 16474206, 16482398, 16490590, 16498782, 16506974, 16515166, 16523358, 16531550, 16540825, 16547934, 16556126, 16564318, 16572510, 16580702, 16588894, 16597086, 16605278, 16613470, 16621662, 16629854, 16638046, 16646238, 16654430, 16662622, 16670814, 16679006, 16687198, 16695390, 16752734, 16760926]
private def flatEdges_58 : Array Nat := #[16769118, 16777310, 16785502, 16793694, 16801886, 16810078, 16818270, 16826462, 16834654, 16875614, 17006686, 17014878, 17031262, 17113182, 17121374, 17129566, 17137758, 17147034, 17154142, 17162334, 17170526, 17178718, 17186910, 17195102, 17203294, 17211486, 17220765, 17227870, 17236062, 17244254, 17252446, 17260638, 17268830, 17277022, 17285214, 17293406, 17301598, 17309790, 17318122, 17326315, 17334366, 17375326, 17383518, 17391710, 17399902, 17408554, 17416286, 17449054, 17465437, 17481821, 17555549, 17580126, 17588318, 17621086, 17629278, 17637470, 17645662, 17653854, 17662046, 17670238, 17678430, 17703006, 17809502, 17817694, 17825886, 17834078, 17842270, 17850462, 17858654, 17866846, 17883230, 17940574, 18015390, 18064543, 18096767, 18138272, 18162849, 18171042, 18203811, 18285732, 18350174, 18382937, 18400421, 18424699, 18474152, 18531498, 18564267, 18621605, 18646188, 18670765, 18719918, 18736303, 18769072, 18776843, 18785457, 18793516, 18810076, 18900189, 18916219, 18940573, 18957534, 18998496, 19023013, 19096801, 19129211, 19137762, 19211491, 19227813, 19236068, 19276784, 19317989, 19334309, 19473573, 19506408, 19563685, 19604713, 19621099, 19710843, 19916012, 19997426, 20062962, 20119641, 20300667, 20333435, 20341794, 20366203, 20374765, 20382885]
private def flatEdges_59 : Array Nat := #[20546290, 20554482, 20562009, 20603634, 20792558, 20816229, 20858096, 20923634, 21045273, 21070181, 21119001, 21143909, 21209113, 21258597, 21520698, 21545968, 21610810, 21832948, 21849253, 21980406, 22004069, 22201212, 22316279, 22390009, 22537200, 22635771, 23053155, 23127024, 23200636, 23568698, 24028412, 24110334, 24133989, 24281685, 24355143, 24895818, 25175298, 27215107, 27435901, 27542788, 28108037, 28181766, 13475934, 13910110, 14327902, 14573662, 16539742, 18809501, 18809961, 18939929, 18997273, 12746846, 13475934, 14329097, 14803038, 16539742, 18809501, 21610521, 22634521, 25174301, 13475934, 14328957, 14631006, 14803038, 15573086, 16539742, 18810123, 25133074, 25174516, 28016658, 28180498, 29360146, 29401110, 18014333, 18530329, 18563097, 18702361, 18810125, 18939929, 18956313, 18997734, 19505177, 25174198, 20922393, 20938777, 21610521, 22200345, 22315033, 22388761, 22634671, 22708249, 23199769, 23478297, 23568409, 25175263, 22634521, 22708249, 25174301, 12009566, 12017758, 12492894, 12746846, 13476041, 13631582, 13721694, 13910110, 14057652, 14082142, 14147678, 14213214, 14329102, 14491742, 14631006, 14753886, 14803145, 14901342, 15024222, 15048798, 15220830, 15269982, 15573086, 16089182, 16212062, 16375902, 16539849, 17219678, 17268830, 18810127]
private def flatEdges_60 : Array Nat := #[18998544, 13475934, 14327902, 15384670, 16539742, 18809501, 9314398, 18809773, 18809924, 19210265, 18809965, 19210265, 19505177, 22388761, 22634521, 25175251, 13477141, 13721694, 14329110, 16212062, 16375902, 16539742, 18810135, 14213214, 14327902, 13475934, 14327902, 18810084, 18530329, 18809993, 19505177, 13475934, 14329115, 15482974, 15573086, 16212062, 16539742, 18809512, 18530329, 18808881, 14329117, 14328043, 22200345, 22634521, 14327902, 18810144, 25894930, 27033618, 27090962, 27213842, 27435026, 27541522, 28934162, 29745170, 29810706, 20922393, 21053465, 21610521, 22200345, 22315033, 22388761, 22634690, 23060505, 23199769, 23363609, 23568409, 25175330, 27541915, 29361383, 22634521, 23060505, 25174301, 12009566, 12124254, 12492894, 12574814, 12746846, 13434974, 13476051, 13721694, 13910110, 14082142, 14213214, 14328979, 14803038, 14901342, 15024222, 15147102, 15220830, 15482974, 15573086, 15671390, 16089182, 16212179, 16244830, 16375902, 16539859, 17219678, 18810147, 19506468, 13475934, 14213214, 14328982, 16466014, 16539742, 18809501, 21446681, 22265881, 25174228, 26403066, 13033566, 13475909, 13721669, 14328025, 14925918, 15122526, 16162910, 16539717, 18531334, 18810151, 22200345, 22634521, 23199769, 25174742, 13475934, 14327902, 16539742, 18810153]
private def flatEdges_61 : Array Nat := #[20374395, 13475934, 14327902, 18810021, 18809438, 14329132, 24256530, 18810158, 14329135, 13475934, 14327902, 16539742, 17842270, 18809501, 20496409, 12009566, 12746846, 18809307, 10970170, 14327902, 16539742, 13475934, 14327902, 14901342, 16539742, 18809501, 14327877, 15024222, 23871513, 18810168, 18809145, 18808857, 24256537, 25174300, 24256569, 25174311, 14327877, 16891998, 18473029, 18531643, 18810172, 18808857, 24354841, 25174300, 14327877, 16891998, 17465438, 18531646, 18809770, 24510489, 18810176, 18809537, 26280118, 17047646, 18120798, 18809148, 25175363, 26361874, 25175365, 18810182, 26402834, 30269723, 18808857, 25175368, 14327877, 17047646, 17465438, 18531657, 18809770, 18809541, 25174337, 18810188, 25174468, 18810190, 25174034, 26804242, 18810192, 18808857, 21831705, 24256537, 24354841, 25174622, 26279954, 26361874, 29163538, 29909010, 23871513, 24256569, 24510489, 25175380, 25862439, 26280186, 16851038, 16893265, 16916574, 17048914, 17080414, 17350750, 17432670, 17465437, 18531667, 18810197, 20857145, 22389060, 25175363, 16891998, 17047646, 18531667, 18809537, 26279954, 26361874, 24256537, 25175384, 17064030, 18810201, 25174034, 26804242, 28180498, 18530329, 18810203, 18808857, 21831705, 25174198, 25894930, 26263570, 26279954, 26370066, 26402834]
private def flatEdges_62 : Array Nat := #[29163538, 29196306, 29212690, 29966354, 20824089, 20922393, 23871513, 23896089, 24240153, 24248345, 24256569, 24281113, 24354841, 24510489, 24543257, 24559641, 25175390, 24256537, 25174622, 26279954, 26361874, 26402834, 25976850, 26271762, 26280034, 26296338, 26312722, 26337298, 26361954, 26402846, 26730514, 27762706, 27861010, 29089810, 29163538, 29909010, 30253074, 27435026, 28180498, 29360146, 20824089, 21397529, 23871545, 23887897, 23897200, 23904281, 23920665, 23994393, 24182809, 24240141, 24248345, 24257719, 24305839, 24363033, 24387609, 24436761, 24511676, 24576025, 24600601, 24772633, 25134433, 25175394, 25862439, 26281315, 28180801, 29360580, 24256537, 24510489, 25174720, 25174198, 28180677, 26280118, 26362079, 28107073, 29909224, 16851038, 16893276, 16908357, 16916574, 16932958, 16949342, 17048925, 17064030, 17072197, 17080414, 17350750, 17432670, 17465437, 17686622, 18473280, 18531679, 18645316, 18720096, 18768196, 18810212, 18997953, 19506533, 20119876, 20857145, 20922671, 21832389, 22389060, 23871802, 24027845, 24257894, 25175399, 26281219, 24354841, 25174622, 18810217, 16932958, 17047646, 18809537, 16891998, 17047646, 17080414, 18809537, 23871513, 24256569, 24510489, 25175380, 16891998, 16932958, 17047646, 18531667, 18810221, 25175363, 22315033]
private def flatEdges_63 : Array Nat := #[22388761, 22634521, 25175250, 18810223, 22388761, 22634521, 25175283, 18810225, 18809571, 25862162, 25894930, 20856857, 20922393, 25175412, 25862162, 26403066, 18810229, 20856857, 22389326, 18809287, 22389060, 20824089, 20922393, 25174143, 25174300, 25895196, 26403101, 18810232, 20545561, 20825465, 20923769, 22315332, 22349139, 22635859, 24257291, 24355595, 25175418, 20922393, 22634521, 24256537, 25174300, 24256537, 25174324, 26279954, 30269441, 22634521, 24895513, 25175422, 23871513, 24256537, 25174720, 24256537, 24600601, 25174720, 23871513, 24256569, 25174720, 25976850, 26279954, 26361874, 29163538, 29909010, 23871513, 24256569, 24510489, 24600601, 25175427, 25174688, 27090962, 27541522, 25175430, 25894930, 26927122, 27090962, 27213842, 27435026, 27541522, 28868626, 28934162, 29810706, 24633369, 25175432, 27541524, 28180722, 25976850, 25175434, 26280186, 27090962, 27213842, 27246610, 27435026, 27541522, 28794898, 28934162, 29696018, 29810706, 27385874, 27541522, 27164690, 25780539, 25788731, 25805115, 25862439, 25895279, 25976850, 26026277, 26214695, 26281356, 26363277, 26404238, 26943783, 27050279, 27541801, 28582183, 28770625, 28934465, 29565223, 29639108, 29811140, 30269481, 27213946, 27435026, 27541626, 27541799, 27435303, 19996693, 20070425, 20144153]
private def flatEdges_64 : Array Nat := #[20471833, 20496409, 20504601, 20537369, 20660537, 20791741, 20816317, 20825468, 20857145, 20923773, 21070137, 21143865, 21258553, 21398911, 21446969, 21521792, 21611904, 21709509, 21988037, 22004025, 22201729, 22267241, 22316418, 22348100, 22389441, 22635908, 23037248, 23101764, 23201125, 23569089, 23872901, 23945540, 23978297, 23995783, 24133945, 24257929, 24511243, 24896907, 25175439, 25862439, 25896336, 26281361, 26371474, 26404243, 30433281, 30687274, 29450258, 30270869, 25175446, 24256869, 24256537, 24355129, 24256869, 24281401, 24355119, 25175363, 28794898, 27214006, 27541686, 28108187, 26281372, 3531540, 3547471, 3613007, 3629391, 3637583, 3645775, 3653967, 3662159, 3670351, 3678543, 3686735, 3694927, 3711438, 3736341, 3785039, 3793231, 3801878, 3842843, 3924121, 3932313, 3940505, 3957071, 3965263, 3997849, 4072220, 4079769, 4096797, 4104990, 4112846, 4121038, 4129230, 4137577, 4145843, 4169881, 4178719, 4186914, 4195061, 4203128, 4219033, 4243609, 4251801, 4259993, 4268836, 4284582, 4293240, 4301350, 4309798, 4326183, 4334120, 4366489, 4374863, 4391247, 4399746, 4408104, 4415823, 4424489, 4440609, 4457094, 4465452, 4497561, 4505935, 4514605, 4522319, 4530511, 4539182, 4563761, 4571471]
private def flatEdges_65 : Array Nat := #[4579663, 4587855, 4596047, 4604725, 4612431, 4621110, 4628815, 4653879, 4661890, 4669775, 4677967, 4686648, 4694841, 4702543, 4711226, 4719419, 4727625, 4735311, 4744010, 4751695, 4759887, 4768079, 4776781, 4784976, 4793169, 4800847, 4817231, 4825938, 4833615, 4842323, 4849999, 4858191, 4866383, 4874575, 4890959, 4916056, 4923727, 4931919, 4940633, 4948303, 4956495, 4965213, 4972879, 4981071, 4989570, 4997455, 5005647, 5014146, 5022031, 5030739, 5038415, 5054799, 5063298, 5071183, 5079902, 5088100, 5120646, 5129061, 5136719, 5144911, 5161833, 5169798, 5177679, 5185871, 5194605, 5227390, 5268353, 5292931, 5342084, 5349711, 5366661, 5374287, 5382479, 5391238, 5398863, 5423439, 5431631, 5440392, 5448585, 5456778, 5464399, 5472591, 5481355, 5488975, 5497167, 5505359, 5513551, 5521743, 5530513, 5546899, 5571476, 5579669, 5587279, 5595471, 5604246, 5612440, 5620047, 5628827, 5644623, 5652815, 5661597, 5710753, 5743522, 5751401, 5767503, 5775695, 5792079, 5800271, 5809059, 5816655, 5825154, 5833039, 5841231, 5857615, 5866405, 5874598, 5882191, 5898575, 5906767, 5915266, 5923721, 5931343, 5940135, 5947727, 5956523, 5964111, 5972303, 5980495]
private def flatEdges_66 : Array Nat := #[5988687, 5996879, 6005071, 6013263, 6021455, 6029647, 6037839, 6046031, 6070607, 6078799, 6086991, 6095183, 6111567, 6120066, 6127951, 6144335, 6152527, 6160719, 6168911, 6185900, 6193487, 6209871, 6218063, 6235054, 6242639, 6250831, 6259023, 6267215, 6316367, 6325168, 6333322, 6340943, 6349745, 6365519, 6373711, 6381903, 6390706, 6407049, 6414671, 6422863, 6431055, 6439861, 6447439, 6463823, 6472015, 6480207, 6488399, 6496591, 6504783, 6521733, 6537551, 6545743, 6553935, 6570936, 6603087, 6611279, 6619471, 6628281, 6635855, 6644047, 6652239, 6660431, 6669242, 6676815, 6693199, 6702011, 6709583, 6717775, 6725967, 6734780, 6742351, 6750543, 6758735, 6766927, 6775119, 6783311, 6791503, 6800318, 6808512, 6816079, 6824271, 6832463, 6840655, 6848847, 6857039, 6865231, 6873423, 6881615, 6889807, 6897999, 6906191, 6914383, 6922575, 6930767, 6938959, 6947151, 6955343, 6963535, 6971727, 6979919, 6988111, 6996303, 7004495, 7012687, 7020879, 7029071, 7037263, 7045455, 7053647, 7061839, 7070031, 7078223, 7086415, 7094607, 7102799, 7110991, 7119183, 7127375, 7135567, 7143759, 7151951, 7160143, 7168335, 7176528, 7226306, 7275462, 7307881, 7323983]
private def flatEdges_67 : Array Nat := #[7332175, 7365577, 7397993, 7406539, 7414732, 7422569, 7438953, 7447502, 7471721, 7479987, 7496015, 7504207, 7513039, 7521161, 7529424, 7536975, 7545167, 7553359, 7561551, 7569743, 7578579, 7586127, 7594319, 7603162, 7619549, 7644128, 7652245, 7659855, 7668047, 7676897, 7685092, 7692623, 7701481, 7733583, 7742092, 7750636, 7783410, 7816098, 7823977, 7857141, 7881718, 7905897, 7914487, 7930547, 7939064, 7954767, 7971151, 7979343, 8003919, 8012331, 8037371, 8053759, 8086121, 8176642, 8184840, 8225385, 8234006, 8241769, 8258153, 8266776, 8282729, 8290921, 8315894, 8323689, 8331881, 8340506, 8348265, 8365085, 8397854, 8405609, 8414241, 8422435, 8430629, 8454761, 8463398, 8471314, 8479787, 8487981, 8495721, 8504583, 8512105, 8520297, 8536681, 8553378, 8561257, 8569449, 8577641, 8585833, 8594696, 8602217, 8618601, 8627466, 8643177, 8652044, 8668066, 8684137, 8693009, 8717302, 8725549, 8733289, 8749986, 8758034, 8766057, 8782441, 8790633, 8799506, 8807017, 8823401, 8839948, 8881427, 8922388, 8938163, 8963352, 8979737, 8987638, 8996122, 9069852, 9085545, 9094430, 9102623, 9118313, 9135393, 9250068, 9298934, 9306729, 9315621, 9331305, 9347689]
private def flatEdges_68 : Array Nat := #[9372265, 9389046, 9422118, 9438504, 9511842, 9520163, 9528226, 9536810, 9545003, 9568873, 9618733, 9643312, 9806441, 9814633, 9823537, 9831017, 9913650, 9994857, 10028339, 10585396, 10887785, 10920553, 10937653, 10970422, 10986807, 11002473, 11846969, 11863354, 11919806, 11937085, 11953466, 12010815, 12109121, 12141226, 12158266, 12198570, 12231994, 12280490, 12297530, 12494146, 12657091, 12666180, 12715335, 12723514, 12748106, 12993867, 13034810, 13247821, 13264203, 13279914, 13296954, 13403471, 13419851, 13452602, 13477206, 13722967, 13911362, 14083418, 14214466, 14329192, 14804290, 14902594, 14927210, 14959274, 15025474, 15222082, 15483562, 15574338, 15869259, 15909546, 16033099, 16049466, 16090475, 16213314, 16377196, 16541038, 16810666, 16893296, 17048946, 17122675, 17147211, 17220930, 17466742, 18474359, 18531707, 18810260, 19997426, 20857145, 20923799, 22316440, 22390169, 22635930, 25175453, 4727119, 8503913, 25175113, 25485330, 18810272, 24043545, 25174141, 13475934, 14329249, 14418014, 15024222, 16539742, 16572510, 17219678, 18810123, 23896089, 25174622, 18810275, 4727119, 8504738, 14329252, 8503731, 25174448, 16539742, 18810279, 8504744, 25174044, 18810282, 8504747, 13475934, 14328962, 14958686, 15024222, 16539742, 16662622]
private def flatEdges_69 : Array Nat := #[18809512, 4563279, 4727119, 8504749, 14328490, 18669593, 18808881, 14329263, 16375902, 8364649, 8504752, 18809242, 14329266, 8504755, 18809441, 8503944, 29302786, 29401110, 18810295, 14329272, 5227957, 6391222, 8504761, 23199769, 16539742, 18810299, 8504764, 18809442, 9166942, 11599966, 15966302, 18809179, 6275407, 6390706, 8504767, 8503661, 18809145, 29302802, 29401110, 29523986, 30007314, 19398681, 19562553, 21225497, 25092124, 25175490, 29302906, 29360259, 29401443, 9166942, 11599966, 14327864, 15966302, 18810307, 19505284, 19562853, 25174374, 26280065, 29303079, 19562941, 25175493, 6275407, 6391233, 8504772, 18530914, 18810310, 6537310, 5227976, 6537551, 8503680, 25591826, 29302802, 29401219, 19563384, 19619972, 22634870, 24895862, 25175499, 6538117, 6570355, 8504003, 9912930, 14328515, 18473344, 18810316, 6390095, 9437619, 6390095, 8504003, 19619972, 25174625, 18810320, 6390095, 8503667, 8503667, 25591826, 25862162, 25894930, 26370066, 26402834, 27435026, 27541522, 28221458, 29401106, 29556754, 30270669, 19619865, 19996697, 20062233, 20447257, 20545561, 20553753, 20856857, 20922393, 21250073, 22388761, 22634521, 24281113, 24354841, 24895513, 25175508, 25862162, 9298014, 9388126, 9437278, 9913172, 10633310, 10682462]
private def flatEdges_70 : Array Nat := #[11223134, 11255902, 12304478, 12345438, 13476205, 14082142, 14328173, 16089182, 16375902, 16539742, 17465438, 17481822, 17555550, 18014302, 18473054, 18810325, 20856857, 17465438, 18809145, 19996697, 25174311, 6439247, 7176527, 7225679, 8185281, 8364367, 8504790, 13477335, 14329303, 17465438, 18810328, 29302802, 30269443, 31531010, 19415065, 19562521, 20217881, 20578329, 25175514, 9388126, 10788958, 16375902, 18810331, 30269521, 25175517, 8504796, 18810334, 22200345, 22634521, 25174034, 14327902, 18810336, 8184143, 8504801, 8504003, 18808988, 8504804, 8503685, 8503819, 9224286, 8504808, 8503679, 9224286, 18809179, 8504811, 14328192, 25591826, 29401219, 25175534, 18810351, 9224286, 14327864, 8504817, 18473023, 18809179, 19563539, 19619972, 8503778, 9175657, 14329331, 14327870, 13475934, 14328986, 16539742, 17145950, 17219678, 17662046, 18809505, 25092114, 25174038, 18810359, 18997273, 14329336, 16375902, 14327902, 18810110, 23199769, 25174448, 14328322, 16089182, 16212062, 16375902, 16539742, 18810363, 14327864, 16375902, 18809269, 19562514, 18810366, 14329343, 18808855, 29401110, 14329345, 14327864, 18808855, 16375902, 16539742, 16375964, 18810203, 13477201, 14082142, 14329350, 16089182, 16375902, 16539742, 18810223, 12271710, 12271710]
private def flatEdges_71 : Array Nat := #[18809179, 24240153, 24354841, 25174034, 13475934, 14327902, 18810378, 13475901, 14327869, 16375869, 16023646, 16023646, 18809179, 19398681, 19472395, 19562553, 25092124, 25174430, 27435137, 29302906, 29360259, 29401443, 22388761, 25174213, 14327864, 14753853, 15967570, 16023646, 16056414, 16376322, 18810383, 19505284, 19564048, 25174374, 18809179, 19562853, 30269462, 31490049, 25174039, 29402643, 14327864, 18810388, 19562521, 25092124, 25174145, 29360259, 29401506, 15966302, 18810390, 19505284, 19562521, 25174145, 29302906, 29401506, 18810392, 18808855, 19562521, 25174114, 25468946, 26804242, 28000274, 28180498, 29360146, 30031890, 29302882, 29319186, 29401110, 29523986, 29573138, 29843474, 30007314, 29360131, 29401110, 29360146, 30269442, 31531010, 30269443, 31531010, 31531009, 31612929, 31670273, 31711233, 31752193, 31907841, 29810710, 29966358, 30056470, 30269462, 30474262, 30687254, 30998550, 31211542, 31491616, 31531010, 18980892, 18997271, 19398713, 19406873, 19416567, 19423257, 19439641, 19456025, 19564059, 19578905, 19619863, 19996695, 20176921, 21225497, 22634519, 22855705, 22978585, 24354839, 24403993, 24461337, 24895511, 25092195, 25133185, 25149569, 25175580, 25593373, 26370177, 26402839, 27435137, 27541527, 28180856, 28221463, 29253655, 29294691]
private def flatEdges_72 : Array Nat := #[29304350, 29361695, 29402657, 30007418, 30032003, 30056866, 19562521, 25174395, 29402643, 19562521, 25175514, 29360259, 20119577, 22388761, 24281113, 25175281, 28180677, 25175583, 31522817, 28164114, 30271015, 30433283, 25175592, 28221858, 28107128, 28172417, 29303016, 29999235, 30007493, 29302906, 14753853, 14803000, 15967581, 15975166, 16023646, 16056414, 16376322, 16539704, 17555512, 17604702, 18014264, 18055890, 18063882, 18137151, 18384410, 18473016, 18530646, 18661432, 18718783, 18784319, 18810402, 18998819, 19398970, 19506724, 19564069, 19605030, 19621417, 21832054, 24027510, 25092545, 25175594, 28108331, 25174044, 29401106, 18810413, 18810403, 16089182, 16375902, 16539742, 18810225, 18810102, 19562521, 25174145, 29360259, 18810418, 19505284, 29253650, 29302802, 29360146, 29401106, 29966354, 30056466, 19415065, 19472409, 19505177, 19562521, 19619865, 24559641, 25175604, 27435036, 29360146, 29401210, 22388761, 25174905, 18810421, 19505177, 19621430, 29302802, 29401110, 29917202, 30007314, 19398681, 19562553, 24535065, 25092124, 25175608, 29302906, 29360259, 29401443, 18810425, 19505284, 19562853, 25174374, 19563685, 21520409, 21610521, 22315033, 22634521, 22913049, 25174688, 25894930, 27090962, 27213842, 27435026, 27541522, 28868626, 28934162, 29810706]
private def flatEdges_73 : Array Nat := #[30220306, 20815897, 20922393, 21233689, 21520409, 21610521, 21643289, 22200345, 22315065, 22388761, 22487065, 22634553, 23019545, 23035929, 23093273, 23101497, 23199769, 23568409, 25175613, 27541524, 28180722, 22855705, 25174145, 22855705, 25092124, 25174430, 29302906, 29360259, 29401443, 27385884, 27541532, 29401520, 29532178, 29622290, 29638674, 29679634, 29696018, 29810706, 30171154, 29679634, 29810710, 30154770, 25780303, 25788545, 25895325, 27091073, 27213953, 27377692, 27385985, 27435137, 27541918, 28770362, 28795009, 28934520, 29304386, 29402691, 29523986, 29565059, 30008900, 29302802, 29401219, 29302906, 29360259, 29401443, 29696122, 29745283, 29811043, 19400252, 19441031, 19564094, 19620263, 20447257, 20791370, 20922498, 21225497, 21258372, 21520758, 21610870, 22061430, 22201919, 22315382, 22389110, 22636096, 23094698, 23200118, 23568758, 24895945, 25093697, 25175621, 25591829, 27215403, 27436614, 27543111, 29304392, 29361737, 29402698, 27541635, 22634628, 23060612, 25175628, 27541701, 22315365, 22388761, 22634853, 23101797, 25175630, 22388868, 25174374, 29696018, 28795009, 29304402, 27214182, 27541862, 28108371, 8675756, 8693237, 9168374, 9175657, 9184761, 9225722, 9249139, 9257577, 9298355, 9314739, 9389564, 9438717, 9643520, 9913858]
private def flatEdges_74 : Array Nat := #[10084969, 10322537, 10330771, 10412691, 10634755, 10748521, 10756755, 10781331, 10790404, 10797491, 11256197, 11362786, 11519493, 11567795, 11601415, 11608499, 11633257, 11920904, 11936128, 12011017, 12140928, 12273163, 12296563, 12345733, 12387852, 12493507, 12658189, 12665215, 12748302, 13336965, 13418879, 13477393, 13722307, 13911570, 14059029, 14083607, 14214681, 14329388, 14755374, 14804527, 14901955, 14958976, 15024835, 15221443, 15327616, 15483264, 15573699, 15967792, 15974835, 16025137, 16048499, 16089795, 16213555, 16377399, 16541242, 17146239, 17220291, 17400191, 18474555, 18810443, 19506765, 19564111, 19621456, 20857442, 22636113, 25175636, 18997276, 19415065, 19562521, 25174395, 29402643, 18810454, 18998829, 14329431, 14329163, 16375902, 18810418, 19505284, 13476275, 14329434, 16212339, 16375902, 16540019, 16540986, 17465438, 18809773, 16377437, 16891998, 16891998, 18809156, 13477471, 14329440, 19562820, 18810466, 26280065, 25175652, 18810469, 17047646, 19562820, 25175652, 15967847, 18810472, 17047646, 18809541, 23871513, 23904281, 24256569, 24510489, 25174720, 26361884, 26280065, 26361985, 29163578, 29303236, 19400064, 19564139, 19996695, 23871862, 24256886, 25093740, 25175661, 26281515, 26280294, 15967850, 16892288, 17047935, 18531938, 18810478]
private def flatEdges_75 : Array Nat := #[19563928, 25175663, 18810472, 22315332, 22634820, 23101764, 24257291, 27213953, 27541633, 29304402, 26281587, 19564146, 20496994, 22636133, 25175668, 49616, 82385, 131539, 139732, 147924, 180689, 188889, 205268, 213457, 221649, 238033, 254426, 303581, 336337, 401887, 459226, 483807, 508378, 557539, 590309, 614865, 631249, 639441, 664062, 672257, 680452, 705031, 729612, 770591, 778784, 803362, 811556, 819749, 827943, 852516, 860713, 868896, 877088, 885280, 893484, 901677, 909856, 926254, 975459, 983653, 991700, 1000039, 1016424, 1049194, 1057386, 1073773, 1081965, 1090080, 1106546, 1131123, 1172085, 1180113, 1188470, 1196663, 1204857, 1213050, 1221244, 1237630, 1245737, 1262209, 1278417, 1286688, 1303072, 1311363, 1319556, 1327648, 1335941, 1352226, 1360519, 1376907, 1409568, 1417760, 1426061, 1434255, 1442336, 1450528, 1458807, 1507985, 1515988, 1524180, 1548915, 1557140, 1589866, 1606176, 1614368, 1630871, 1647257, 1680028, 1688170, 1696415, 1704554, 1720938, 1729187, 1753764, 1761957, 1778342, 1786539, 1794592, 1811062, 1901009, 1925808, 1934002, 1991348, 2015697, 2097696, 2114080, 2122422, 2163384]
private def flatEdges_76 : Array Nat := #[2171345, 2204347, 2212530, 2220585, 2236960, 2245152, 2261536, 2269728, 2277920, 2286112, 2294304, 2302496, 2310852, 2318880, 2327072, 2335264, 2343456, 2351648, 2359840, 2368032, 2376224, 2384416, 2392775, 2400800, 2408992, 2417184, 2433568, 2441760, 2482641, 2499104, 2507296, 2532006, 2539985, 2548426, 2589392, 2630356, 2638553, 2671322, 2695900, 2712286, 2728673, 2736749, 2745061, 2753133, 2769517, 2777833, 2802410, 2810603, 2826988, 2843089, 2892241, 2908909, 2916817, 2933489, 2941684, 2949585, 2957856, 2965969, 2982521, 2990838, 2998902, 3007008, 3015200, 3023392, 3031584, 3039776, 3048071, 3056160, 3064352, 3080736, 3113425, 3138001, 3146493, 3162880, 3178961, 3195649, 3261162, 3293954, 3326417, 3343110, 3367590, 3384074, 3392269, 3400465, 3408659, 3416742, 3425694, 3433126, 3441318, 3474156, 3483039, 3499429, 3532198, 3564198, 3589545, 3597037, 3687852, 3720622, 3728038, 3737009, 3768998, 3802548, 3843514, 4162284, 4244925, 4285146, 4301530, 4350682, 4466110, 4564416, 4661978, 4728263, 4916670, 5080521, 5088702, 5129674, 5227981, 5440218, 5481934, 5531087, 5653962, 5711313, 5866202, 5915354, 5957071, 6275764, 6325714, 6333907]
private def flatEdges_77 : Array Nat := #[6391257, 6440415, 6538722, 6571475, 6620618, 6735331, 6809034, 7120357, 7226854, 7266931, 7276007, 7513577, 7529962, 7603692, 7783870, 7857638, 7914989, 7980522, 8054256, 8185330, 8234484, 8357350, 8504917, 8693336, 9070061, 9168473, 9315931, 9389660, 9438814, 11601505, 11937379, 12666470, 13477481, 14329456, 16541297, 18810485, 3424934, 3425037, 3425695, 18809976, 19333145, 19619865, 13475934, 14329466, 14360670, 15024222, 15220830, 15573086, 16539742, 18809501, 4727119, 8504955, 9093737, 9437801, 975316, 3425916, 3736230, 13475934, 14213214, 14327902, 14393438, 16539742, 18809501, 4727119, 8504958, 3425919, 8504629, 3425921, 13475934, 14329249, 14418014, 15024222, 16539742, 17219678, 18810123, 4727119, 8504963, 14329252, 975316, 3425924, 3498662, 13475934, 14082142, 14327902, 14467166, 16539742, 18809501, 4727119, 8504966, 3425927, 30269441, 31490049, 25175689, 18810506, 14329483, 8504972, 3425933, 8504226, 3425935, 13475934, 14328954, 14491742, 14803038, 15220830, 16539742, 17219678, 18809501, 4727119, 8504977, 8692329, 664179, 3425938, 4727316, 3425940, 8503390, 14327902, 18808857, 13475934, 14327902, 14540894, 14901342, 16539742, 18809501, 4728470, 8184425, 8504983, 8716905, 9437801]
private def flatEdges_78 : Array Nat := #[14329194, 771733, 3425944, 4727119, 8233577, 8504584, 8594025, 3425946, 4727119, 8504630, 3425948, 13475934, 14329097, 14803038, 16539742, 18809501, 4727119, 8504990, 8626793, 8692329, 664179, 3425951, 4727119, 8504588, 8651369, 8692329, 664179, 3425953, 18472985, 18808857, 19021849, 19619865, 25174141, 13475934, 14329507, 14680158, 14901342, 16539742, 18809501, 4727119, 8504996, 3425957, 8503390, 18810233, 13475934, 13721694, 14328958, 14712926, 16539742, 18809501, 4728487, 8505000, 3425961, 29401613, 18810539, 14329516, 8505005, 18809678, 14329519, 8505008, 8503783, 8691806, 18809145, 24911890, 24944658, 25042962, 25174516, 26148882, 26976274, 28016658, 28180498, 29360146, 29401186, 18014333, 18530329, 18563097, 18810547, 18939929, 18956313, 18997734, 19505177, 25174198, 20922393, 21610521, 22200345, 22315033, 22388761, 22634982, 22708249, 23199769, 23568409, 25175263, 27541532, 29401520, 12009566, 12492894, 12746846, 13476327, 13631582, 13721694, 13910110, 14057652, 14082142, 14213214, 14329524, 14491742, 14631006, 14753886, 14803431, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16540135, 17219678, 18810549, 18998544, 13475934, 14328295, 14803038, 16539742, 18809501, 4563279, 4728498, 4841807]
private def flatEdges_79 : Array Nat := #[4965269, 5030223, 5227397, 5529935, 5955919, 6439247, 6734159, 7602511, 8233577, 8266345, 8505014, 8626793, 8651369, 8693431, 9314921, 14329154, 14327869, 18810413, 8505017, 18808860, 29401106, 14329531, 14327869, 18808860, 29302802, 29401186, 30474241, 30687233, 30998529, 31211521, 31490049, 31531009, 31752193, 31907841, 29810706, 29966354, 30056466, 30271167, 31490049, 18997276, 19415065, 19562521, 19619868, 19996700, 22634524, 24354844, 24895516, 25175742, 25591836, 26402844, 27541532, 28221468, 29253660, 29402816, 14803005, 15974494, 16539709, 17555517, 18014269, 18382909, 18473021, 18810561, 18998829, 27541532, 29401520, 22636077, 25175747, 27541532, 29401520, 8692140, 9183849, 9437612, 9914044, 10634941, 11256236, 12345772, 13337004, 13477561, 14329538, 14804526, 16541230, 18810564, 14329390, 19996700, 18810567, 771758, 975464, 1107633, 1507955, 2163315, 2310688, 2589185, 3146355, 3162790, 3195558, 3293862, 3425976, 3842675, 4728506, 7225971, 7856755, 8184435, 8505029, 8693446, 14329544, 13475934, 14327902, 14819422, 14901342, 16539742, 18809501, 4727119, 8505034, 19619865, 25174044, 18810572, 14329549, 3146406, 3425995, 3531430, 8505038, 24895506, 25174034, 25280530, 28221458, 29401106, 18810576, 13475934]
private def flatEdges_80 : Array Nat := #[14329553, 14868574, 14901342, 16539742, 18809501, 4727119, 8505042, 3426003, 8504374, 3426005, 8503825, 3843799, 8503828, 3426008, 14327809, 22634497, 27541505, 9914074, 10633745, 13476369, 14328337, 14901777, 16540177, 18810587, 19996673, 18810589, 4728535, 8505052, 14329566, 30269734, 30687233, 19997205, 25175776, 8503830, 18810593, 8503828, 14328340, 14901780, 18809358, 22635022, 25174541, 8503828, 14328340, 18810596, 8503830, 14328340, 27541505, 10633749, 13476373, 14328341, 14901781, 16540181, 22635029, 25175784, 25175689, 28181005, 29360653, 28107277, 18530830, 18810602, 18997774, 19505678, 25175787, 25895437, 26673153, 27091469, 27214349, 27435533, 27542029, 27607565, 28934669, 29811213, 20374037, 20546069, 20922894, 21611022, 22200846, 22315534, 22389262, 22635022, 22733326, 23200270, 23568910, 25175789, 9914089, 10495030, 10585142, 10634294, 10683446, 10789942, 12010004, 12493332, 12747284, 13476372, 13722132, 13910548, 14082580, 14213652, 14329580, 14541332, 14680596, 14803476, 14819860, 14869012, 14901780, 15024660, 15221268, 15573524, 16089620, 16212500, 16376340, 16540180, 16605716, 17220116, 18810606, 19997205, 14329584, 18810608, 26280461, 19997205, 24257038, 25175795, 18810612, 22635029, 23568917, 25175784, 19998454, 3843807]
private def flatEdges_81 : Array Nat := #[4097749, 4196053, 4563486, 4728546, 4916963, 4989470, 5063198, 5228261, 5530142, 5956126, 6439454, 6735590, 7602718, 8234727, 8505071, 8693479, 9316071, 9914097, 10634994, 13477618, 14329589, 14903026, 16541426, 18810615, 18809371, 14329593, 8505082, 8503837, 14328348, 25591809, 29303309, 19563022, 25175806, 18810623, 25593576, 22635036, 25175809, 9914109, 10633757, 12493341, 13476381, 14329600, 14901789, 16540189, 18810626, 19997212, 18810628, 976533, 1935062, 2311897, 3426040, 3843835, 4728572, 8505091, 14329605, 27541522, 29810706, 30269441, 25175815, 14327902, 16539742, 18810632, 8505097, 3426058, 3425005, 25894930, 27541522, 20922393, 22634521, 25175821, 13475934, 14327902, 15024222, 16539742, 18810638, 4563279, 4727426, 6439247, 8505103, 975316, 3426064, 5529935, 8504629, 3426066, 7602511, 8504076, 3426068, 25174862, 14327902, 18810646, 8505111, 1106464, 3426072, 13475934, 14328962, 14958686, 15024222, 16539742, 18809512, 4563279, 4727119, 8505114, 14328490, 975316, 3426075, 3719846, 8504813, 4727432, 4726878, 8183902, 8503390, 13475934, 14327902, 18808857, 30433281, 30539777, 30687233, 30998529, 31211521, 31531009, 31752193, 25485330, 25591826, 25894930, 26402834, 27541522, 28221458, 29401106]
private def flatEdges_82 : Array Nat := #[29450258, 30271263, 19619865, 19996697, 20545561, 20922393, 22634521, 24354841, 24895513, 25175840, 5226590, 6439006, 7225438, 8183902, 8503863, 9437278, 9913172, 10633310, 11255902, 12345438, 13475934, 14328375, 15024222, 16539742, 17555550, 18014302, 18473812, 18810657, 19619865, 20922393, 25174141, 8503390, 14327902, 15024222, 18809720, 8503390, 14327902, 16539742, 18808857, 8503390, 9437278, 14327902, 18808857, 8503390, 14327902, 18809427, 13475934, 14328842, 15024222, 16539742, 18809501, 18161689, 18399257, 18473017, 18530329, 18620441, 18669593, 18735129, 18809987, 18997273, 19021849, 19226649, 19333145, 19472409, 19505177, 19562521, 19619865, 20922393, 21848089, 24043545, 25175052, 28180498, 28221562, 25894930, 27090962, 27213842, 27435026, 27541522, 27680786, 28934162, 29810706, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25175849, 12009566, 12492894, 12746846, 13361246, 13476874, 13590622, 13721694, 13910110, 14082142, 14213214, 14329640, 14360670, 14418014, 14803038, 14901342, 14917726, 14925918, 14958686, 15025162, 15220830, 15573086, 16089182, 16212062, 16375902, 16540682, 16679006, 17219678, 18473640, 18810666, 19620882, 20922393, 22635363, 25175061, 24354841, 25174034, 14327902, 18810668, 14327902]
private def flatEdges_83 : Array Nat := #[18809421, 25894930, 26263570, 26279954, 26370066, 26402834, 29212690, 29966354, 20922393, 23896089, 24240153, 24256537, 24281113, 24354841, 24559641, 25175855, 24354841, 24559641, 25174622, 26402941, 28222031, 16908382, 17072222, 18474323, 18810672, 19621681, 19997262, 20922393, 22635086, 24355824, 25175858, 25894930, 26403101, 20545561, 20922393, 22635881, 24355595, 25175860, 3736014, 3843869, 4301262, 4564766, 4728610, 5228323, 5531428, 5957413, 6440598, 6734159, 7406185, 7604006, 7881321, 8185639, 8233577, 8315497, 8364649, 8430185, 8505131, 8692329, 8716905, 8987241, 9093737, 9298537, 9314921, 9388649, 9439015, 10986089, 12011309, 12748590, 13477226, 14329651, 15025514, 16541034, 18810677, 20922393, 22635086, 18473023, 18809179, 19562521, 19619972, 14329655, 1212884, 1507796, 1679978, 2163156, 2310688, 2589140, 2728557, 3146196, 3426102, 3498662, 3719846, 4728254, 8505144, 14328007, 8505146, 3426107, 8503913, 8692329, 3426109, 13475934, 14327902, 16539742, 18809898, 4727119, 8505151, 3426112, 25174034, 29360146, 30269441, 18810690, 14329667, 8505156, 3426117, 29302802, 30269441, 25175879, 18810696, 14329673, 3424934, 8505162, 14327902, 18809427, 8505164, 3426125, 27541522, 28934162, 30269441, 22634521]
private def flatEdges_84 : Array Nat := #[25175887, 14327902, 18810704, 8505169, 3426130, 13475934, 14327902, 15220830, 16539742, 18810638, 4563279, 4727426, 6439247, 8505172, 3426133, 5227397, 8504226, 3426135, 12746846, 14327902, 8505177, 3426138, 25174143, 14327902, 18810716, 4727119, 8505181, 3426142, 14327902, 18808857, 3843510, 4727119, 8505184, 1679904, 2310688, 3426145, 6734159, 8503913, 3426147, 28221458, 30269441, 25175909, 14327902, 18810726, 8505191, 1810976, 3426152, 13475934, 14328965, 15147102, 15220830, 16212062, 16539742, 18809501, 4563279, 4727119, 8505194, 9314921, 3426155, 8233577, 8503913, 3426157, 7225438, 8503390, 9437278, 18809145, 8503390, 9437278, 25894930, 27090962, 27213842, 27435026, 27541522, 27852818, 28934162, 29810706, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 22839321, 23199769, 23568409, 25175921, 12009566, 12492894, 12746846, 13197406, 13475934, 13672542, 13721694, 13910110, 14082142, 14213214, 14328968, 14360670, 14491742, 14803038, 14901342, 15024222, 15114334, 15122526, 15147102, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17219678, 18810738, 13475934, 14327902, 15220830, 16539742, 18809501, 4563279, 4728687, 5227397, 5529935, 5957488, 6439247, 6734159, 7406185, 7604006, 8233577]
private def flatEdges_85 : Array Nat := #[8430185, 8505203, 8692329, 8987241, 9093737, 9314921, 9439092, 14329154, 14328515, 19619865, 19996697, 18810743, 14329720, 2310688, 2802342, 3343014, 3426165, 3736230, 6439247, 8505206, 9439097, 12746846, 13475934, 14327902, 15269982, 16539742, 18809501, 4727119, 8505211, 8692329, 9437801, 3146406, 3426172, 8505038, 14328469, 8505214, 3426175, 3424934, 8504813, 19619865, 25174034, 8503390, 14327902, 18810754, 13475934, 14327956, 15335518, 16539742, 18809874, 18810673, 4728707, 8184425, 8505220, 9437801, 14329733, 3426182, 13475934, 14327902, 16539742, 18809501, 4727119, 7225961, 8505224, 9437801, 9478761, 14329146, 2310688, 3426185, 14328456, 19677209, 25174034, 18810764, 3843979, 8503913, 14329741, 3426190, 24895513, 25174034, 18810768, 3932777, 8503913, 14329745, 3426194, 4727119, 6734159, 8504594, 8798825, 10134121, 14328179, 2589350, 3426196, 8505237, 18473054, 18808857, 9978473, 14329751, 3424934, 8505240, 13475934, 14327902, 16539742, 18809615, 4727119, 8505242, 3426203, 25174034, 28180498, 30269441, 18810781, 14329758, 8505247, 3426208, 28106770, 30269441, 18808857, 25175970, 14329763, 8505252, 3426213, 4727119, 8505224, 10789481, 2163366, 3426215, 8505256, 3424948, 8503487, 27090962]
private def flatEdges_86 : Array Nat := #[27541522, 28934162, 29810706, 30269441, 22634521, 25175980, 26673746, 9912345, 13475934, 14327902, 16539742, 18810797, 19996697, 3844011, 4727119, 7602511, 8505262, 18810799, 3426224, 8504766, 27435026, 30269441, 25175986, 13475934, 14327902, 18810803, 8505268, 3426229, 27213842, 30269441, 25175991, 14327902, 18810808, 8505273, 3426234, 8504826, 3426236, 13475934, 14327902, 15573086, 16539742, 18809501, 4727119, 8505278, 3426239, 5955919, 8503913, 3426241, 2310688, 3424934, 12009566, 14327902, 8505284, 3426245, 13477141, 14329110, 16212062, 16375902, 16539742, 18810135, 4563279, 4727119, 8505287, 8962739, 9314921, 3426248, 13721694, 14327902, 8505290, 3426251, 13910110, 14327902, 8505293, 3426254, 8504601, 3426256, 25175126, 26968082, 28180498, 29360146, 18530329, 18810834, 18939929, 18997273, 19210265, 19505177, 25174198, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25176020, 12009566, 12492894, 12746846, 13475934, 13721694, 13910110, 14082142, 14213214, 14329811, 14803038, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17219678, 18810837, 4563279, 4727426, 5227397, 5529935, 5955919]
private def flatEdges_87 : Array Nat := #[6439247, 6734159, 7602511, 8233577, 8505302, 8626793, 8692329, 8962665, 9314921, 14329154, 10633875, 14328515, 2310688, 3426263, 8505304, 14327902, 15024222, 8505306, 3426267, 14327902, 17219678, 8505309, 3426270, 21610521, 14327902, 18810848, 8505313, 3426274, 8504602, 3426276, 27090962, 27541522, 28934162, 29810706, 22634521, 25176038, 13475934, 14327902, 14803038, 16539742, 18810855, 4727119, 7602511, 8505320, 27541532, 25176042, 14329259, 18810859, 3426281, 8505324, 14327902, 14901342, 8505326, 3426287, 13475934, 14327902, 18808857, 3801423, 3843510, 8505329, 2310688, 3426290, 19996690, 8504088, 18810868, 30318593, 30359553, 30687233, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 26673170, 27541522, 28221458, 29401106, 30271478, 19275801, 19619865, 19677209, 19996697, 22634521, 24354841, 24895513, 25176055, 27541522, 9011294, 9437278, 9478238, 9913172, 10633310, 10821726, 11255902, 12345438, 13475934, 14327902, 16539742, 16728158, 17555550, 18014302, 18473054, 18810872, 3686735, 3801423, 3844085, 3924303, 4727119, 7225679, 8184143, 8505337, 18810799, 8504757, 2589216, 2728480, 3146272, 3162656, 3426298, 3844091, 8504766, 3843510, 3924303, 8505184, 3426301, 14327902, 18810768, 3932495]
private def flatEdges_88 : Array Nat := #[8505343, 3426304, 4727119, 8505204, 3426306, 13475934, 14328970, 15482974, 15573086, 16212062, 16539742, 18809512, 4727119, 8505348, 9069161, 9314921, 14328490, 3426309, 8504813, 14328765, 8505351, 3426312, 8503865, 18809145, 18161689, 18530329, 18735129, 18809996, 18997273, 19226649, 19333145, 19505177, 19619865, 25174198, 25894930, 27090962, 27213842, 27435026, 27541522, 28663826, 28934162, 29810706, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25176076, 12009566, 12492894, 12746846, 12943454, 13476409, 13721694, 13860958, 13910110, 14082142, 14213214, 14329867, 14360670, 14631006, 14803038, 14901342, 15024222, 15220830, 15466590, 15482974, 15507550, 15573561, 16089182, 16212062, 16375902, 16540217, 17219678, 18810893, 19620882, 4563279, 4728842, 4743503, 5227397, 5529935, 5824847, 5955919, 6119759, 6439247, 6734159, 7602511, 8233577, 8505358, 8651369, 8692329, 9069161, 9314921, 14329154, 18809179, 19619972, 9437647, 9912783, 14329872, 3343014, 3426319, 3736230, 8505361, 8504607, 3426323, 18808857, 18997273, 19619865, 13475934, 14329877, 15622238, 16539742, 18809615, 4727119, 8505366, 29401106, 30056466, 19619865, 25176088, 18810905, 19621734, 14329882, 3146406, 3426327, 8505371]
private def flatEdges_89 : Array Nat := #[4727119, 6439247, 8503913, 3426333, 8503913, 9314921, 3426335, 13475934, 14328842, 15695966, 16539742, 18809501, 4727119, 5955919, 8505377, 14329203, 3426338, 18014233, 18808857, 19619865, 19677209, 25174213, 13475934, 14329892, 15728734, 16539742, 18809501, 4727119, 8505381, 3426342, 14328367, 8505384, 9478763, 14328660, 3844137, 8505386, 3426347, 18808857, 24895513, 25174034, 14329901, 3932780, 8505390, 3426351, 22634521, 23568409, 25174301, 13475934, 14328974, 15794270, 16539742, 18810929, 4727119, 8505394, 20217881, 18810932, 14329909, 3426355, 8505398, 12746846, 13475934, 14327902, 15851614, 16539742, 18809501, 4727119, 8505400, 3426361, 25175422, 18810939, 8503913, 14329916, 3426365, 25894930, 30269441, 25176127, 14327902, 18810944, 4727119, 8505409, 3426370, 14327902, 18808921, 4727119, 8505412, 3426373, 8504609, 3426375, 22315033, 14327902, 18810953, 8505418, 3426379, 8504619, 3426381, 13475934, 14327902, 15573086, 16539742, 18810153, 4727119, 5227397, 8505423, 3426384, 3425043, 14327902, 18809720, 3843510, 8505427, 3426388, 23568409, 14327902, 18810966, 8505431, 3426392, 8503913, 14328490, 3426394, 12009566, 13475934, 14327902, 15933534, 16539742, 18809501, 4727119, 8505436, 3426397, 8503390]
private def flatEdges_90 : Array Nat := #[9314398, 25550849, 30269441, 31490049, 25176160, 26132498, 26968082, 28000274, 28180498, 29360146, 18202649, 18530329, 18810977, 18997273, 19210265, 19316761, 19505346, 25174198, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29745170, 29810706, 20922393, 21610521, 22200345, 22315033, 22388761, 22634690, 23060505, 23199769, 23568409, 25176163, 27541915, 29361383, 12009566, 12492894, 12574814, 12746846, 13476051, 13721694, 13910110, 14082142, 14213214, 14329954, 14803038, 14901342, 15024222, 15147102, 15220830, 15482974, 15573086, 16089182, 16212179, 16375902, 16539859, 17219678, 18810980, 19506468, 13475934, 14328019, 16212062, 16539742, 18809501, 4563279, 4727690, 5227397, 5456207, 5529935, 5875807, 5955919, 6332751, 6439247, 6734159, 7447145, 7602511, 8233577, 8505445, 8692329, 8962665, 9069161, 9316454, 14329154, 16375902, 18808964, 25591811, 29302802, 30269443, 31531010, 19562521, 25176169, 29360259, 16375902, 18810986, 19505284, 22634628, 25175628, 9388649, 13477992, 14082419, 14329963, 16212339, 16375902, 16540019, 18810988, 14328179, 3426407, 4728275, 8505453, 9316462, 13475934, 14327902, 16228446, 16539742, 18809501, 4727119, 8505456, 3426417, 3924646, 8505454, 13475934, 13721694, 14328765, 16244830, 16539742]
private def flatEdges_91 : Array Nat := #[18809501, 4727426, 8505459, 9314921, 9437801, 3426420, 8505454, 13475934, 14327902, 16212062, 16539742, 18809501, 4727119, 8505462, 3426423, 8505454, 18808857, 19505177, 19619865, 13475934, 13910110, 14329977, 16318558, 16539742, 18809501, 4727119, 8233577, 8505466, 3426427, 8505454, 25174114, 29360146, 29401106, 18811005, 19603481, 13475934, 14213214, 14329982, 16466014, 16539742, 18809501, 4727119, 8505471, 9421417, 31531009, 31907841, 29401106, 30271617, 31531010, 25176194, 29401963, 18811011, 14329988, 3426432, 8505477, 30687233, 31752193, 31858689, 26402834, 30271623, 25176200, 18811017, 14329994, 3424934, 8505483, 31211521, 31752193, 31883265, 28221458, 30271629, 25176206, 18811023, 14330000, 3424934, 8505489, 13475934, 14327902, 14901342, 16539742, 16605278, 18809501, 4727119, 8505491, 14327902, 16539742, 18808857, 3843510, 8505493, 3843510, 8505184, 13475934, 14327956, 15024222, 16539742, 16679006, 18809501, 4727119, 8505496, 14329203, 30269441, 30359553, 31531009, 24896021, 25176218, 18811035, 13475934, 14330012, 16539742, 18809501, 4727119, 8505501, 19996690, 25174311, 30269734, 8504088, 18811039, 22635055, 25174034, 30269441, 8503944, 14328456, 18811041, 8504088, 10633234, 13475858, 14327826, 16539666, 22634514]
private def flatEdges_92 : Array Nat := #[27541522, 24895490, 25174114, 28180498, 29360146, 30269441, 31490049, 18530863, 18811045, 18997807, 19505711, 25174198, 28106770, 19276335, 20373522, 20545554, 20922927, 21611055, 22200879, 22315567, 22389295, 22635055, 23200303, 23568943, 25176020, 25894930, 26673170, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 9914532, 10494143, 10584255, 10633407, 10682559, 10789055, 11453064, 12010120, 12493448, 12747400, 13476488, 13542024, 13722248, 13910664, 14082696, 14213768, 14330022, 14803592, 14901896, 15024776, 15221384, 15573640, 15729288, 16089736, 16212616, 16229000, 16376456, 16540296, 17220232, 18811047, 14329844, 18810868, 19996690, 24257071, 25174720, 26279954, 18811051, 22634514, 23568402, 27541522, 19998893, 4097963, 4196267, 4564406, 4728992, 5228706, 5531062, 5957046, 6030774, 6440374, 6736035, 7603638, 8234891, 8505512, 8693643, 9316235, 9914537, 10635434, 13478058, 14330028, 16541866, 18811054, 13475934, 14328042, 16539742, 18809505, 4727119, 8505520, 14329163, 12009566, 13475934, 14327902, 16539742, 16793694, 18809501, 4727119, 8505522, 24256537, 25174034, 18811060, 8503913, 14330037, 8505493, 8505427, 8505184, 20545561, 25174034, 8503390, 10633310, 14327902, 18811066, 22634521, 23568409, 25174610, 9912345]
private def flatEdges_93 : Array Nat := #[13475934, 14327902, 16539742, 18811068, 19996697, 20545561, 4729019, 8505533, 10986089, 18811070, 8505329, 22634521, 23199769, 25174034, 14327902, 16539742, 18811073, 8505538, 22200345, 22634521, 23199769, 25175887, 9912345, 13475934, 14327902, 16539742, 18811076, 20374392, 4727119, 5227397, 8505541, 9537619, 18810799, 13475934, 14327902, 18809183, 8505543, 22315033, 25174034, 14327902, 18811081, 8505546, 8504801, 21610521, 25174034, 14327902, 18811085, 8505550, 14327902, 18809393, 4727119, 8505552, 13475934, 14327902, 16539742, 17219678, 18810638, 4563279, 4727426, 6439247, 8505554, 25174826, 12492894, 14327902, 18811092, 4727119, 7405903, 8505557, 9913172, 14327902, 18808857, 4727119, 6734159, 7881039, 8505559, 25591826, 25862162, 25894930, 26370066, 26402834, 27435026, 27541522, 28221458, 29401106, 30270669, 19619865, 19996697, 20062233, 20545561, 20553753, 20856857, 20922393, 22388761, 22634521, 24281113, 24354841, 24895513, 25176281, 25862162, 9388126, 9437278, 9913172, 10633310, 10682462, 11223134, 11255902, 12304478, 12345438, 13476205, 14328173, 16375902, 16539742, 17465438, 17481822, 17555550, 18014302, 18473054, 18811098, 20856857, 4728257, 6390095, 6439247, 7176527, 7225679, 8185281, 8505563, 13477335, 14329303]
private def flatEdges_94 : Array Nat := #[17465438, 18810328, 8503390, 14327902, 18809875, 13910110, 14327902, 18809875, 4727119, 8235229, 8505566, 25174887, 14082142, 14327902, 18811104, 4727119, 8364367, 8505569, 25174891, 14213214, 14327902, 18811107, 4727119, 8429903, 8505572, 20922393, 22634521, 25174034, 8503390, 14327902, 18811110, 8503390, 14327902, 18810726, 8503390, 14327902, 18810646, 30359553, 30400513, 30433281, 30466049, 30474241, 30515201, 30531585, 30539777, 30588929, 30638081, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31105025, 31137793, 31178753, 31211521, 31268865, 31326209, 31334401, 31399937, 31473665, 31490049, 31531009, 31588353, 31629313, 31686657, 31727617, 31752193, 31801345, 31825921, 31858689, 31883265, 31907841, 25280530, 25354258, 25485330, 25550866, 25591826, 25673746, 25681938, 25739282, 25780242, 25788434, 25862162, 25894930, 26034194, 26148882, 26263570, 26279954, 26370066, 26402834, 26443794, 26517522, 26566674, 26673170, 26705938, 26812434, 26976274, 27090962, 27213842, 27435026, 27541522, 27729938, 27942930, 28016658, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28450834, 28467218, 28581906, 28934162, 29212690, 29253650, 29302802, 29360146, 29401106, 29450258, 29491218, 29564946, 29810706, 29966354]
private def flatEdges_95 : Array Nat := #[30056466, 30271722, 31490049, 31531010, 18997273, 19021849, 19161113, 19226649, 19333145, 19415065, 19472409, 19505177, 19562521, 19619865, 19677209, 19775513, 19816473, 19947545, 19996697, 20062233, 20119577, 20217881, 20267033, 20373529, 20414489, 20439065, 20520985, 20545561, 20553753, 20561945, 20578329, 20594713, 20611097, 20660249, 20733977, 20791321, 20815897, 20856857, 20922393, 21258265, 21291033, 21610521, 21848089, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 23830553, 23896089, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 24862745, 24896372, 24911897, 24920089, 24944665, 25010201, 25042969, 25092121, 25176299, 25862162, 25895034, 28180498, 28221562, 29360146, 29401210, 8691806, 8716382, 8986718, 9093214, 9183326, 9298014, 9314398, 9388126, 9437278, 9478238, 9609310, 9666654, 9863262, 9913172, 9977950, 9986142, 10027102, 10133598, 10182750, 10248286, 10362974, 10461278, 10494046, 10584158, 10633310, 10682462, 10788958, 10821726, 10985566, 11092062, 11141214, 11223134, 11255902, 11362398, 11419742, 11526238, 11608158, 11690078, 12009566, 12304478, 12345438, 12394590, 12492894, 12746846, 13107294, 13336670, 13475934, 13721694, 13910110, 14082142, 14213214, 14327991, 14803038, 14901342, 15024222, 15220830]
private def flatEdges_96 : Array Nat := #[15573086, 15974494, 16089182, 16212062, 16375902, 16539742, 16728158, 16908382, 16990302, 17072222, 17219678, 17457246, 17465438, 17481822, 17555550, 17768542, 17915998, 17965150, 18014356, 18063454, 18104414, 18137182, 18161758, 18292830, 18382942, 18399326, 18432094, 18473840, 18497630, 18530670, 18620510, 18669662, 18735198, 18811116, 18997273, 19505177, 19620730, 20856857, 20922725, 24895802, 25174909, 10027860, 18809145, 19996697, 25174311, 17555550, 18809145, 17465438, 18530670, 18809770, 18809277, 18810233, 25174300, 30998529, 31105025, 31211521, 31473665, 31531009, 31686657, 31752193, 31858689, 30433281, 30540070, 30689523, 31268865, 25592103, 25895207, 26279954, 26403111, 27541799, 28221735, 29401383, 29450258, 30271732, 19620153, 19998073, 20545849, 20922681, 22634809, 23568409, 24256537, 24355129, 24895804, 24944953, 25176309, 5030223, 5062991, 5228775, 5529935, 5955919, 6119759, 6283599, 6324559, 6332751, 6390095, 6439554, 6578511, 6734159, 7176527, 7226286, 7274831, 7366888, 7405903, 7602511, 7858409, 7881039, 8184450, 8235229, 8315215, 8364367, 8429903, 8505581, 8693600, 9316192, 9438484, 9914606, 10028896, 10635503, 11257146, 12346682, 13477335, 13722938, 14330096, 16540986, 17465438, 17556794, 18015546, 18399326]
private def flatEdges_97 : Array Nat := #[18475249, 18532594, 18811126, 14327902, 15573086, 18808857, 8505592, 14327902, 18014302, 18811085, 8505594, 14327902, 14803038, 18808857, 8505596, 14327902, 14901342, 18808857, 14901342, 18808857, 8505598, 14330111, 14901342, 18808857, 8691806, 14327902, 18808857, 8505601, 8693600, 8716382, 14327902, 18808857, 8505603, 5227397, 8184143, 8504801, 14327902, 18809183, 18809183, 8505543, 13478150, 14330119, 18809183, 14327902, 18473054, 18811081, 8505609, 30556161, 30687233, 30998529, 31211521, 31399937, 31531009, 31752193, 25591826, 26026002, 26402834, 27541522, 28221458, 28934162, 29401106, 30271755, 19619865, 19996697, 20496409, 20922393, 21291033, 22200345, 22634521, 23199769, 24354841, 24862745, 24895513, 25176332, 9437278, 9913172, 10633310, 11255902, 12345438, 13475934, 14327902, 15024222, 16539742, 17555550, 18014302, 18473054, 18811149, 14328660, 18809720, 22634521, 25174034, 15024222, 16539742, 17555550, 18014302, 18473054, 18811149, 18809720, 23199769, 24354841, 24862745, 24895513, 25176332, 19620728, 19997560, 20497272, 20923256, 21291896, 22201208, 22636818, 23199769, 24354841, 24862745, 24895513, 25176332, 6570885, 7226245, 8184709, 8505614, 9439315, 9914639, 10635347, 11257939, 12347475, 13477971, 14330128, 15026449, 16541969]
private def flatEdges_98 : Array Nat := #[17557777, 18016529, 18475281, 18811155, 14327902, 16089182, 16539742, 18808857, 5529935, 8184143, 8505621, 14327902, 16212062, 18808857, 8505623, 13475934, 14327902, 16375902, 18808857, 8505625, 30605313, 30687233, 30998529, 31211521, 31531009, 31629313, 31752193, 25591826, 26214418, 26402834, 27541522, 28221458, 29401106, 29810706, 30271771, 19619865, 19996697, 20480025, 21143577, 22634521, 23199769, 24354841, 24895513, 25176348, 9437278, 9913172, 10494046, 10633310, 11255902, 11526238, 12345438, 12394590, 13475934, 14327902, 15220830, 16089182, 16539742, 17555550, 17768542, 18014302, 18473054, 18811165, 6439247, 7227172, 8184143, 8505630, 9439381, 14329146, 16540986, 18810328, 19619865, 22634521, 23199769, 25174034, 14327902, 16539742, 18811168, 16539742, 18811168, 23199769, 25174034, 18811171, 19622179, 22636835, 23199769, 25174034, 8505633, 14330146, 16541988, 18811173, 9093214, 14327902, 18808857, 8505639, 9298014, 9437278, 13475934, 14327902, 18808857, 5955919, 8505641, 9314398, 14327902, 18808857, 8505643, 9316192, 9388126, 14327902, 18808857, 8184143, 8505645, 30687233, 30949377, 30998529, 31211521, 31531009, 31686657, 31752193, 25591826, 26402834, 27050002, 27541522, 28221458, 29401106, 29966354, 30271791, 19619865, 19816473]
private def flatEdges_99 : Array Nat := #[19996697, 20455449, 21069849, 22634521, 24354841, 24559641, 24895513, 25176368, 8986718, 9298014, 9437278, 9913172, 10633310, 11255902, 12345438, 13475934, 14327902, 16539742, 17555550, 17768542, 18014302, 18473054, 18811185, 6439247, 7225679, 7274831, 8184143, 8505650, 9438484, 14329146, 18810328, 9478238, 14327902, 18808857, 8505652, 9437278, 14327902, 18809720, 8505654, 6439247, 8505184, 8184143, 8505329, 30539777, 30687233, 30998529, 31211521, 31531009, 31588353, 31752193, 25591826, 25894930, 26402834, 27541522, 28221458, 29401106, 29564946, 30271802, 19619865, 19996697, 20439065, 20545561, 20922393, 21258265, 22634521, 24354841, 24895513, 25176379, 9437278, 9913172, 10633310, 11255902, 12345438, 13475934, 14327902, 16539742, 17555550, 18014302, 18473054, 18811196, 7225679, 8184143, 8505661, 14329146, 18810328, 9666654, 14327902, 18810754, 8505663, 9863262, 9913172, 13475934, 14327902, 18808857, 6734159, 8505665, 30564353, 30687233, 30744577, 30998529, 31211521, 31531009, 31752193, 25591826, 26075154, 26402834, 26517522, 27541522, 28221458, 29401106, 30271811, 19619865, 19996697, 20373529, 22634521, 24354841, 24895513, 25176388, 9437278, 9584734, 9609310, 9863262, 9913172, 10027102, 10133598, 10633310, 11092062, 11255902]
private def flatEdges_100 : Array Nat := #[12345438, 13475934, 14327902, 16539742, 17555550, 17915998, 18014302, 18473054, 18811205, 22634521, 7119183, 7225679, 7881039, 8184143, 8505670, 9914287, 18810799, 9977950, 14327902, 18473054, 18808857, 8505672, 9913172, 10027102, 14327902, 18808857, 8505674, 9913172, 14327902, 16539742, 18808857, 8505676, 9913172, 10133598, 14327902, 18808857, 8505678, 10182750, 14327902, 18014302, 18808857, 8505680, 8505559, 13475934, 14328986, 16539742, 17145950, 17219678, 18809505, 8505683, 14329163, 19775506, 25092114, 25175195, 25485330, 28180498, 29360146, 18530329, 18811221, 18956313, 18997273, 19505177, 24027161, 25174198, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 24756249, 25176020, 25894930, 11755614, 12009566, 12492894, 12746846, 13475934, 13697118, 13721694, 13910110, 14082142, 14213214, 14330198, 14418014, 14491742, 14803038, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17113182, 17121374, 17145950, 17219678, 17678430, 18811223, 26279954, 26402834, 19997278, 23896089, 24256537, 25176409, 26402941, 17072222, 18811226, 22635235, 25174981, 7602511, 8233577, 8364649, 8505688, 8692329, 9314921, 12748147, 13477235, 14330203, 16541043, 17220979, 18811228, 24895506, 25174034]
private def flatEdges_101 : Array Nat := #[28221458, 29401106, 18811230, 13475934, 14330207, 16539742, 17268830, 18809501, 8505696, 8692329, 14329203, 14328042, 8505698, 13475934, 14328377, 16539742, 17334366, 18809615, 26402834, 29212690, 24354841, 25176421, 18811238, 8184425, 8505700, 9437801, 14330215, 12492894, 13475934, 14327902, 16539742, 18809501, 26402834, 26443794, 30269734, 25176426, 18811243, 8505705, 14330220, 25591826, 28278802, 30269441, 25176430, 18811247, 8503913, 14330224, 25681938, 30269441, 25176434, 18811251, 8503913, 14330228, 7602511, 8184143, 8504826, 24895513, 25175991, 14327902, 18811255, 8505720, 30646273, 30687233, 30998529, 31211521, 31531009, 31752193, 31825921, 25591826, 25894930, 26402834, 27090962, 27541522, 27942930, 28221458, 28934162, 29401106, 29810706, 30271866, 19619865, 19996697, 20152345, 22634521, 24133657, 24354841, 24895513, 25176443, 9248862, 9437278, 9913172, 10633310, 11255902, 12345438, 13475934, 14327902, 16539742, 17219678, 17555550, 18014302, 18292830, 18473054, 18811260, 26403410, 27541799, 30269734, 19996697, 25176446, 8184143, 8505725, 14329108, 18811263, 27541522, 28221458, 28934162, 30269441, 22634521, 25176449, 14327902, 18811266, 18811266, 28934162, 30269441, 25176453, 27543941, 28223877, 28934162, 30269441, 22636934, 25176455]
private def flatEdges_102 : Array Nat := #[8505731, 14330244, 18811272, 14328362, 8505738, 13475934, 14327902, 16539742, 17416286, 18809898, 26402834, 29966354, 24354841, 25176461, 18811278, 8184425, 8505740, 9437801, 14330255, 8505224, 10027625, 14329146, 8503913, 9978473, 14329751, 27541522, 29401106, 29810706, 30269441, 25176467, 14327902, 16539742, 18811284, 16539742, 18811284, 25174512, 18811287, 27542000, 29401584, 29810706, 30269441, 25176473, 8505749, 14330262, 16542104, 18811290, 19948053, 25174114, 25468946, 25862162, 26132498, 28180498, 29360146, 18530329, 18811292, 18997273, 19316761, 19505177, 20856857, 24027161, 25174198, 25862162, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 20856857, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 23625753, 25176478, 25862162, 26370333, 11952222, 12009566, 12492894, 12722270, 12746846, 13475934, 13721694, 13910110, 14082142, 14213214, 14330269, 14803038, 14901342, 14958686, 15024222, 15147102, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17145950, 17219678, 18811295, 20856857, 22634815, 25174310, 19999137, 24256537, 25174383, 17465438, 18530670, 18811298, 22634809, 25175442, 8233577, 8505760, 8692329, 9314921, 10027625, 13477335, 13722938, 14330275, 16540986, 18811300]
private def flatEdges_103 : Array Nat := #[13475934, 13910110, 14328842, 16539742, 18809501, 14328660, 14327902, 18809875, 18808857, 25175054, 30433281, 30687233, 30998529, 31211521, 31399937, 31473665, 31531009, 31727617, 31752193, 31883265, 25591826, 26386450, 26402834, 27541522, 28221458, 29401106, 30271914, 19619865, 19996697, 20054041, 22634521, 24281113, 24354841, 24895513, 25042969, 25176491, 28222478, 16539742, 17490014, 17555550, 18014302, 18475433, 18811308, 19620883, 25176493, 18809875, 27542542, 22635539, 25176496, 8505766, 9405033, 9437801, 9914791, 10635104, 11256425, 12345961, 13478312, 13912488, 14330286, 16542127, 18811313, 30474241, 30271923, 25176500, 18811317, 8503913, 14330294, 8505224, 14329146, 30998529, 31211521, 31399937, 30271929, 22634521, 25176506, 18811323, 31399937, 30271933, 25176510, 22636991, 8504226, 14330300, 18811328, 14327988, 8505794, 13475934, 14082142, 14327902, 16539742, 18809501, 30687233, 31686657, 30271941, 25176518, 18811335, 8505796, 9437801, 14330312, 31211521, 31531009, 31727617, 30271946, 19619865, 25176523, 18811340, 8503913, 14330317, 13475934, 14213214, 14327902, 16539742, 18809501, 30687233, 31858689, 26402834, 30271952, 25176529, 18811346, 8505807, 14330323, 8503913, 14330000, 31531009, 31752193, 31907841, 29401106, 30271958, 25176535]
private def flatEdges_104 : Array Nat := #[18811352, 8503913, 14330329, 13475934, 14328009, 14803038, 16539742, 18809501, 9437278, 14327902, 18809427, 13475934, 14327902, 16539742, 17219678, 17678430, 18809501, 18530329, 18718745, 18809935, 18997273, 19505177, 25174198, 25894930, 27050002, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 20922393, 21069849, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23347225, 23568409, 25176543, 12009566, 12157022, 12492894, 12746846, 13451358, 13475934, 13721694, 13910110, 14082142, 14164062, 14213214, 14330334, 14803038, 14901342, 15024222, 15220830, 15573086, 15695966, 16089182, 16212062, 16375902, 16539742, 17219678, 17268830, 18811360, 25174034, 26517522, 30269442, 18014399, 18811362, 13475934, 14330339, 16539742, 17842270, 18809501, 18473151, 18809391, 9978535, 14330341, 13475934, 14327902, 16539742, 18809874, 18808857, 19505177, 25174034, 14330344, 9913172, 14327902, 18809427, 30269441, 30744577, 25176555, 18474038, 18811372, 13475934, 14330349, 16539742, 18809501, 18808857, 18997273, 25174034, 14330351, 25174058, 28106770, 30269441, 31490049, 18014333, 18475505, 18530329, 18809534, 18997273, 19505177, 25176562, 28180498, 29360146, 25894930, 26075154, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 20922393, 21610521]
private def flatEdges_105 : Array Nat := #[22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25176564, 25894930, 26075154, 26673170, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 10493977, 10584089, 10633241, 10682393, 10788889, 12010324, 12493652, 12747604, 12895060, 13476692, 13722452, 13771604, 13910868, 14082900, 14213972, 14330355, 14803796, 14902100, 15024980, 15221588, 15385428, 15573844, 16089940, 16212820, 16376660, 16540500, 17220436, 17843028, 18811381, 20373529, 20545561, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25176566, 18530329, 18808857, 25174034, 14330360, 13475934, 14328043, 16539742, 18809512, 13475934, 14327902, 16539742, 18810123, 18808857, 20373529, 11256427, 13475934, 14330364, 16539742, 18809501, 13475934, 14327902, 16539742, 18810929, 14327902, 17219678, 18808857, 25174034, 26673170, 18811392, 12346023, 13475934, 14330369, 16539742, 18809501, 22634521, 23199769, 25175815, 13475934, 14327902, 16089182, 16539742, 18811395, 14327902, 15220830, 18808857, 14327902, 15024222, 18808857, 13476918, 18809365, 14328886, 18809358, 30269441, 30826497, 25176585, 18811402, 22634521, 25174610, 10634298, 10684935, 13478408, 14330379, 14901342, 16539742, 18811404, 18809117, 30269441, 30998529, 25176591, 18811408, 25894930, 27090962]
private def flatEdges_106 : Array Nat := #[27213842, 27435026, 27541522, 28934162, 29810706, 30269441, 31490049, 20922393, 21610521, 22200345, 22315033, 22388761, 22634521, 23199769, 23568409, 25176594, 26673437, 28180498, 29360146, 11256699, 12009566, 12347918, 12492894, 12746846, 13478417, 13721694, 13910110, 14082142, 14213214, 14328511, 14803038, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17219678, 18530329, 18811411, 18997273, 19505177, 20374395, 25174198, 14213214, 14327902, 18808857, 14082142, 14327902, 18808857, 13910110, 14327902, 18808857, 13721694, 14327902, 18808857, 27435026, 27541522, 30269441, 22388761, 22634521, 25176601, 13475934, 14327902, 16375902, 16539742, 18811418, 12746846, 14327902, 18808857, 12492894, 13475934, 14327902, 16539742, 18811404, 12009566, 14327902, 18808857, 12492894, 14327902, 13477201, 14329350, 16375902, 16539742, 18810223, 13721694, 14328765, 14082142, 14327902, 25174114, 26804242, 28180498, 29360146, 18530329, 18811427, 18997273, 19505177, 25174198, 12009566, 12492894, 12746846, 13475934, 13721694, 13910110, 14082142, 14213214, 14330404, 14803038, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17219678, 18810837, 14327902, 15220830, 14327902, 14803038, 14327902, 18810764, 14327902, 16089182]
private def flatEdges_107 : Array Nat := #[16539742, 14327902, 16212062, 13475934, 14327902, 16375902, 22634521, 23199769, 25175081, 13475934, 14328377, 15573086, 16089182, 16540217, 18811436, 20267033, 25174034, 14327902, 18811438, 23896089, 25174034, 14327902, 18014302, 18811440, 12009566, 13475934, 14327902, 18810378, 14327902, 18473054, 18811060, 24281113, 25174034, 14327902, 18811444, 30687233, 30924801, 30998529, 31211521, 31473665, 31531009, 31752193, 25591826, 26402834, 26943506, 27541522, 28221458, 29212690, 29401106, 30272054, 19619865, 19996697, 20922393, 22634521, 23830553, 24240153, 24354841, 24559641, 24862745, 24895513, 25176631, 12296286, 12345438, 13475934, 14327902, 16539742, 16908382, 17555550, 18014302, 18473054, 18811448, 19619865, 24354841, 24559641, 25174034, 14327902, 18811450, 14327902, 16539742, 18810668, 13477202, 14329181, 16089182, 16375902, 16539742, 18810225, 25175126, 28180498, 29360146, 18530329, 18811454, 18939929, 18997273, 19505177, 21831705, 25174198, 12492894, 12746846, 13475934, 13721694, 13910110, 14082142, 14213214, 14330431, 14803038, 14901342, 15024222, 15220830, 15573086, 16089182, 16212062, 16375902, 16539742, 17219678, 18810837, 14327902, 15573086, 13475934, 14328297, 14803038, 16089182, 16540137, 18811436, 25550866, 25591826, 30269441, 25176643, 12492894]
private def flatEdges_108 : Array Nat := #[13475934, 14327902, 18811460, 30408705, 30466049, 30687233, 30998529, 31211521, 31531009, 31752193, 25436178, 25550866, 25591826, 25673746, 26402834, 26443794, 26705938, 27541522, 27729938, 28221458, 28278802, 29401106, 30272070, 19619865, 19996697, 21897241, 22634521, 24354841, 24895513, 24911897, 25176647, 13475934, 14327902, 16539742, 17096798, 17555550, 18014302, 18161758, 18473054, 18811464, 25591826, 25673746, 30269441, 25176650, 14327902, 18811467, 14327902, 18811251, 12746846, 13475934, 14327902, 18810102, 24895513, 25175422, 14327902, 18811471, 26370066, 30269441, 25176657, 14327902, 18811474, 30687233, 30973953, 30998529, 31211521, 31531009, 31752193, 31858689, 25591826, 25894930, 26263570, 26402834, 27541522, 27942930, 28221458, 29212690, 29401106, 29966354, 30272084, 19619865, 19996697, 22003737, 22634521, 24354841, 24895513, 25176661, 13475934, 14327902, 16048222, 16539742, 17072222, 17555550, 18014302, 18137182, 18473054, 18811478, 25591826, 26443794, 30269441, 25176664, 14327902, 18811481, 26517522, 30269441, 25176667, 14327902, 18811484, 26566674, 30269441, 25176670, 14327902, 18811487, 14327902, 16539742, 18809421, 14327902, 18811247, 28393490, 30269441, 25176675, 14327902, 18811492, 26402834, 28221458, 29212690, 30269441, 24354841, 25176678]
private def flatEdges_109 : Array Nat := #[14327902, 18811495, 29450258, 30269441, 25176681, 14327902, 18811498, 26402834, 29401106, 29966354, 30269441, 25176684, 14327902, 18811501, 18530329, 18810004, 18997273, 19210265, 19505177, 20856857, 21831705, 25174198, 18808889, 22388761, 25174213, 25174034, 27435026, 30269442, 30359553, 30433281, 30466049, 30474241, 30539777, 30588929, 30638081, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31105025, 31137793, 31178753, 31211521, 31268865, 31399937, 31473665, 31490049, 31531009, 31629313, 31686657, 31727617, 31752193, 31825921, 31858689, 31883265, 31907841, 25280530, 25485330, 25550866, 25591826, 25673746, 25681938, 25862162, 25894930, 26148882, 26263570, 26279954, 26370066, 26402834, 26443794, 26517522, 26566674, 26673170, 26681362, 26705938, 26722322, 26804242, 26812434, 26968082, 26976274, 27090962, 27213842, 27435026, 27541522, 27713554, 27729938, 27934738, 27942930, 28016658, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28893202, 28934162, 29212690, 29253650, 29302802, 29360146, 29401106, 29450258, 29786130, 29810706, 29966354, 30056466, 30272114, 31490049, 31531010, 28221458, 29401106, 18997273, 19021849, 19210265, 19226649, 19333145, 19415065, 19472409, 19505177, 19562521, 19619865, 19677209, 19775513]
private def flatEdges_110 : Array Nat := #[19816473, 19947545, 19996697, 20062233, 20119577, 20217881, 20267033, 20373529, 20381721, 20545561, 20553753, 20856857, 20922393, 21282841, 21291033, 21544985, 21610521, 21831705, 21848089, 22200345, 22315033, 22388761, 22634521, 23126041, 23199769, 23494681, 23568409, 23830553, 23896089, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 24854553, 24862745, 24898161, 24911897, 24944665, 25010201, 25042969, 25092121, 25176691, 25862162, 26403066, 26804242, 26968082, 27437684, 28180498, 28221562, 29360146, 29401210, 13721694, 13910110, 14082142, 14213214, 14330479, 14753886, 14803038, 14901780, 14925918, 15024222, 15122526, 15220830, 15507550, 15573086, 15966302, 15974494, 16089182, 16212062, 16375902, 16539742, 16711774, 16728158, 16891998, 16908382, 16973918, 16990302, 17047646, 17072222, 17121374, 17219678, 17457246, 17465438, 17481822, 17555550, 17760350, 17768542, 17899614, 17915998, 17965150, 18014356, 18063454, 18137182, 18161758, 18284638, 18292830, 18382942, 18399326, 18475632, 18530670, 18620510, 18669662, 18735198, 18811509, 18997273, 19210265, 19505177, 19621430, 20856857, 21831705, 22389603, 24895802, 25174909, 30359553, 30272119, 25176696, 14327902, 18811513, 30433281, 30272123, 25176700, 14327902, 18811517, 30466049, 25591826, 30272127]
private def flatEdges_111 : Array Nat := #[25176704, 14327902, 18811521, 14327902, 18811317, 30588929, 30272132, 25176709, 14327902, 18811526, 30638081, 30272136, 25176713, 14327902, 18811530, 30539777, 30687233, 30998529, 31105025, 31211521, 31473665, 31531009, 31686657, 31752193, 31858689, 25591826, 26402834, 27484178, 27541522, 28221458, 29401106, 30272140, 19619865, 19996697, 22454297, 22634521, 24354841, 24895513, 24944665, 25176717, 14328765, 16425054, 16539742, 17465438, 17555550, 18014302, 18473054, 18530670, 18811534, 30744577, 30272144, 25176721, 14327902, 18811538, 31137793, 30272148, 25176725, 14327902, 18811542, 31178753, 30272152, 25176729, 14327902, 18014302, 18811546, 18808857, 25174213, 30687233, 30900225, 30998529, 31211521, 31399937, 31473665, 31531009, 31727617, 31752193, 31883265, 25591826, 26402834, 27500562, 27541522, 28221458, 29401106, 30272157, 19619865, 19996697, 22388761, 22634521, 24354841, 24895513, 25042969, 25176734, 14327902, 16441438, 16539742, 17498206, 17555550, 18014302, 18475676, 18811551, 19620197, 25175025, 31268865, 30272161, 19996697, 25176738, 14327902, 18811555, 30687233, 31211521, 31473665, 30272165, 24354841, 25176742, 14327902, 18811559, 30269909, 31490049, 25176745, 14327988, 18811562, 30687233, 30941185, 30998529, 31211521, 31531009, 31629313, 31686657]
private def flatEdges_112 : Array Nat := #[31727617, 31752193, 31907841, 25591826, 26402834, 27516946, 27541522, 28221458, 29401106, 30272172, 31531010, 19619865, 19996697, 22536217, 22634521, 24354841, 24895513, 25092121, 25176749, 14327902, 16375902, 16539742, 17522782, 17555550, 18014302, 18473054, 18669662, 18811566, 30687233, 31531009, 31686657, 30272176, 25176753, 14327902, 18811570, 14327902, 18811340, 30687233, 30965761, 30998529, 31211521, 31531009, 31752193, 31825921, 31858689, 31883265, 31907841, 25591826, 26402834, 27435026, 27541522, 28221458, 29401106, 30272181, 31531010, 19619865, 19996697, 22593561, 22634521, 24354841, 24896372, 25176758, 28221562, 29401210, 14327902, 16515166, 16539742, 17547358, 17555550, 18014302, 18473054, 18735198, 18811575, 14327902, 18811017, 14327902, 18811023, 14327902, 18811352, 18530329, 18645017, 18809534, 18997273, 19505177, 25174198, 18808889, 25174198, 25092114, 25175219, 25485330, 28180498, 29360146, 18530329, 18669593, 18811582, 18997273, 19505177, 21848089, 24043545, 25175139, 26402941, 28221562, 24895506, 25174034, 28221458, 29401106, 30056466, 18811584, 18997273, 19619965, 25174141, 28221458, 28221458, 28278802, 30269482, 18808857, 25176770, 18808857, 25176664, 18808857, 25176434, 28221458, 30056466, 18472985, 18808857, 19619865, 25176774, 18808857]
private def flatEdges_113 : Array Nat := #[20119577, 18530329, 18810039, 18997273, 19505177, 20119577, 22388761, 24281113, 25175281, 28180677, 30433281, 30687233, 30998529, 31105025, 31211521, 31473665, 31531009, 31686657, 31752193, 31858689, 25591826, 26402834, 27541522, 28205074, 28221458, 29401106, 30272202, 18808857, 19587097, 19619865, 19996697, 22347801, 22634521, 24256537, 24354841, 24895513, 24944665, 25176779, 18808857, 25176500, 30687233, 30998529, 31105025, 30272206, 18808857, 25176783, 31211521, 31727617, 30272209, 18808857, 19619865, 25176786, 18808857, 25176753, 31211521, 31883265, 28221458, 30272213, 18808889, 25176790, 28221562, 18808857, 25176200, 18808857, 25176535, 25149458, 25174114, 28180498, 29360146, 30031890, 25174034, 28344338, 25174114, 26370066, 27435026, 28180498, 29360146, 30269442, 31531010, 25174034, 25673746, 30269442, 31752193, 31907841, 25174114, 29401106, 30272222, 31531010, 25174034, 30272176, 25174034, 30271946, 30269441, 30466049, 31752193, 30277633, 30285825, 30294017, 30302209, 30318593, 30326785, 30334977, 30343169, 30351361, 30359553, 30367745, 30375937, 30384129, 30400513, 30408705, 30416897, 30433281, 30441473, 30449665, 30457857, 30466049, 30474241, 30482433, 30490625, 30498817, 30515201, 30531585, 30539777, 30556161, 30564353, 30572545, 30588929, 30597121]
private def flatEdges_114 : Array Nat := #[30605313, 30621697, 30638081, 30646273, 30654465, 30670849, 30687233, 30695425, 30703617, 30711809, 30728193, 30736385, 30744577, 30752769, 30760961, 30769153, 30777345, 30785537, 30793729, 30810113, 30818305, 30826497, 30834689, 30842881, 30851073, 30859265, 30867457, 30883841, 30892033, 30900225, 30908417, 30916609, 30924801, 30932993, 30941185, 30949377, 30957569, 30965761, 30973953, 30982145, 30990337, 30998529, 31006721, 31014913, 31023105, 31031297, 31039489, 31055873, 31064065, 31072257, 31080449, 31088641, 31096833, 31105025, 31113217, 31121409, 31137793, 31145985, 31154177, 31170561, 31178753, 31186945, 31195137, 31203329, 31211521, 31219713, 31227905, 31236097, 31252481, 31260673, 31268865, 31277057, 31285249, 31293441, 31301633, 31309825, 31326209, 31334401, 31350785, 31358977, 31367169, 31375361, 31383553, 31391745, 31399937, 31408129, 31424513, 31432705, 31440897, 31449089, 31457281, 31465473, 31473665, 31481857, 31490049, 31498241, 31514625, 31522817, 31531009, 31539201, 31547393, 31555585, 31563777, 31571969, 31580161, 31588353, 31596545, 31604737, 31612929, 31621121, 31629313, 31645697, 31662081, 31670273, 31678465, 31686657, 31694849, 31703041, 31711233, 31719425, 31727617, 31735809, 31744001, 31752193, 31760385, 31768577, 31776769, 31784961]
private def flatEdges_115 : Array Nat := #[31793153, 31801345, 31809537, 31817729, 31825921, 31834113, 31850497, 31858689, 31866881, 31875073, 31883265, 31891457, 31899649, 31907841, 31916033, 31924225, 31932417, 31211521, 31752193, 31211521, 31531009, 30998529, 31531009, 31612929, 31670273, 31711233, 31752193, 25198610, 25206802, 25214994, 25223186, 25239570, 25247762, 25255954, 25264146, 25272338, 25280530, 25305106, 25321490, 25329682, 25337874, 25354258, 25411602, 25436178, 25452562, 25460754, 25468946, 25485330, 25493522, 25501714, 25509906, 25526290, 25553634, 25559058, 25567250, 25575442, 25583634, 25591906, 25600018, 25608210, 25616402, 25624594, 25632786, 25640978, 25649170, 25657362, 25665554, 25673746, 25681938, 25690130, 25698322, 25706514, 25714706, 25722898, 25739282, 25780242, 25788434, 25862162, 25894930, 26026002, 26034194, 26075154, 26116114, 26124306, 26132498, 26148882, 26157074, 26214418, 26230802, 26263570, 26279954, 26288146, 26304530, 26320914, 26329106, 26345490, 26353682, 26361874, 26370066, 26378258, 26386450, 26394642, 26402914, 26411026, 26419218, 26427410, 26435602, 26443794, 26451986, 26460178, 26476562, 26492946, 26501138, 26509330, 26517522, 26525714, 26533906, 26542098, 26550290, 26558482, 26566674, 26574866, 26583058, 26591250, 26607634, 26615826, 26624018, 26640402]
private def flatEdges_116 : Array Nat := #[26648594, 26656786, 26664978, 26673170, 26681362, 26689554, 26697746, 26705938, 26714130, 26722322, 26738706, 26746898, 26755090, 26763282, 26779666, 26787858, 26796050, 26804242, 26812434, 26845202, 26853394, 26861586, 26943506, 26951698, 26959890, 26968082, 26976274, 27050002, 27066386, 27090962, 27164690, 27213842, 27230226, 27246610, 27295762, 27320338, 27377682, 27385874, 27435026, 27484178, 27500562, 27516946, 27541602, 27607058, 27680786, 27705362, 27713554, 27721746, 27729938, 27738130, 27746322, 27770898, 27787282, 27852818, 27869202, 27885586, 27893778, 27901970, 27910162, 27918354, 27926546, 27934738, 27942930, 27951122, 27967506, 27975698, 27983890, 27992082, 28000274, 28016658, 28033042, 28049426, 28065810, 28074002, 28090386, 28098578, 28106770, 28114962, 28139538, 28155922, 28164114, 28172306, 28180498, 28188690, 28205074, 28213266, 28221538, 28229650, 28254226, 28262418, 28270610, 28278802, 28286994, 28295186, 28311570, 28319762, 28327954, 28336146, 28344338, 28352530, 28360722, 28368914, 28377106, 28385298, 28393490, 28401682, 28409874, 28418066, 28426258, 28434450, 28450834, 28467218, 28581906, 28598290, 28663826, 28721170, 28753938, 28770322, 28786706, 28794898, 28860434, 28868626, 28893202, 28934162, 28950546, 29024274, 29048850, 29065234]
private def flatEdges_117 : Array Nat := #[29098002, 29122578, 29155346, 29163538, 29171730, 29179922, 29188114, 29196306, 29204498, 29212690, 29220882, 29245458, 29253650, 29270034, 29278226, 29286418, 29302802, 29310994, 29335570, 29351954, 29360146, 29368338, 29384722, 29392914, 29401186, 29409298, 29425682, 29433874, 29442066, 29450258, 29458450, 29466642, 29474834, 29483026, 29491218, 29564946, 29589522, 29622290, 29638674, 29679634, 29696018, 29736978, 29745170, 29786130, 29810706, 29835282, 29859858, 29900818, 29909010, 29917202, 29933586, 29941778, 29949970, 29958162, 29966354, 29982738, 29990930, 29999122, 30007314, 30023698, 30031890, 30040082, 30048274, 30056466, 30236690, 30261266, 30272227, 30326785, 30359554, 30416897, 30433590, 30466051, 30474262, 30572545, 30591716, 30640869, 30688069, 30744618, 30829286, 30932993, 30941186, 30965763, 30998550, 31121409, 31137794, 31178755, 31211542, 31492839, 31531010, 29401106, 30269442, 28221458, 30269442, 27541522, 28221458, 29401106, 27435026, 28016658, 28180498, 28344338, 29360146, 28180498, 30269442, 28221458, 28868626, 29196306, 29401106, 30048274, 30270293, 29360146, 30269442, 29401106, 29745170, 29949970, 30040082, 30270293, 31531009, 31490049, 31752193, 30272241, 31490049, 31531010, 18833433, 18849817, 18898969, 18915353, 18939929, 18948121]
private def flatEdges_118 : Array Nat := #[18956313, 18964505, 18980889, 18997423, 19005465, 19013657, 19021849, 19046425, 19071001, 19095577, 19111961, 19128345, 19136537, 19161113, 19193881, 19202073, 19210265, 19226649, 19243033, 19275801, 19300377, 19308569, 19316761, 19333145, 19349529, 19357721, 19374105, 19382297, 19390489, 19398681, 19415065, 19431449, 19447833, 19464217, 19473596, 19488793, 19496985, 19505346, 19513369, 19537945, 19554329, 19562553, 19570713, 19587097, 19595289, 19603481, 19611673, 19622618, 19628057, 19652633, 19661359, 19669017, 19677209, 19685401, 19693593, 19709977, 19726361, 19734553, 19759129, 19767321, 19778267, 19783705, 19791897, 19800089, 19808281, 19816473, 19824665, 19832857, 19841049, 19849241, 19857433, 19865625, 19873817, 19890201, 19914777, 19931161, 19939353, 19948735, 19955737, 19963929, 19972121, 19980313, 19988505, 19997374, 20004889, 20013081, 20021273, 20029465, 20037657, 20045849, 20054041, 20062233, 20078617, 20095001, 20103193, 20111385, 20119577, 20127769, 20135961, 20152345, 20160537, 20185113, 20193305, 20201497, 20209689, 20217881, 20226073, 20234265, 20242457, 20250649, 20258841, 20267033, 20275225, 20283417, 20291609, 20299801, 20307993, 20316185, 20332569, 20340761, 20348953, 20357145, 20365337, 20373529, 20381721, 20389913, 20398105, 20414489]
private def flatEdges_119 : Array Nat := #[20439065, 20455449, 20480025, 20496409, 20520985, 20545561, 20553753, 20561945, 20578329, 20594713, 20611097, 20660249, 20733977, 20791321, 20815897, 20856857, 20922393, 21069849, 21143577, 21258265, 21266457, 21274649, 21282841, 21291033, 21299225, 21348377, 21446681, 21504025, 21520409, 21544985, 21610521, 21659673, 21733401, 21766169, 21815321, 21823513, 21831705, 21848089, 21864473, 21897241, 22003737, 22020121, 22077465, 22110233, 22175769, 22200345, 22265881, 22315065, 22347801, 22388761, 22454297, 22470681, 22487065, 22536217, 22552601, 22560793, 22593561, 22635198, 22708249, 22732825, 22839321, 22863897, 22929433, 22986777, 23019545, 23035929, 23052313, 23060505, 23093273, 23101465, 23126041, 23199769, 23216153, 23224345, 23289881, 23347225, 23388185, 23445529, 23470105, 23494681, 23568409, 23625753, 23691289, 23773209, 23797785, 23805977, 23814169, 23822361, 23830553, 23838745, 23846937, 23863321, 23871513, 23879705, 23896089, 23912473, 23928857, 23978009, 24002585, 24010777, 24018969, 24027161, 24043545, 24059929, 24068121, 24133657, 24158233, 24191001, 24207385, 24240153, 24256569, 24264729, 24272921, 24281113, 24289305, 24297497, 24313881, 24322073, 24330265, 24338457, 24346649, 24355518, 24371225, 24379417, 24395801, 24412185, 24444953, 24469529]
private def flatEdges_120 : Array Nat := #[24502297, 24510489, 24518681, 24526873, 24535065, 24543257, 24551449, 24559641, 24567833, 24584217, 24592409, 24608793, 24657945, 24674329, 24690713, 24756249, 24780825, 24805401, 24813593, 24821785, 24829977, 24838169, 24846361, 24854553, 24862745, 24887321, 24898268, 24903705, 24914653, 24920089, 24936473, 24945524, 24952857, 24961049, 24969241, 24977433, 24985625, 24993817, 25002009, 25011060, 25018393, 25026585, 25034777, 25043828, 25051161, 25059353, 25067545, 25075737, 25083929, 25094879, 25100313, 25108505, 25135840, 25152225, 25176808, 25247762, 25280634, 25468946, 25488105, 25593044, 25673756, 25682331, 25862162, 25895034, 26132498, 26151658, 26372843, 26405612, 26517629, 26673437, 26804242, 26812538, 26968082, 26976378, 27437684, 27542740, 28000274, 28016762, 28076781, 28106874, 28183278, 28223006, 29256431, 29302906, 29362928, 29403890, 30031890, 30056570, 30474241, 30687233, 30998529, 31211521, 31490049, 31531009, 31711233, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272244, 31490049, 19619865, 19996697, 22634521, 22708249, 24354841, 24371225, 24895513, 25176821, 19996697, 25174034, 19505177, 25174213, 25591826, 25681938, 26402834, 27541522, 28221458, 29360146, 29401106, 30040082, 30270293, 19619865, 19996697, 22634521, 23060505]
private def flatEdges_121 : Array Nat := #[24354841, 24526873, 24895513, 25176825, 29360146, 30433281, 31137793, 31211521, 31883265, 25485330, 28016658, 28106770, 28221458, 28278802, 30272251, 20119577, 21848089, 22388761, 24043545, 24281113, 25176828, 28221562, 19914777, 25174198, 28106874, 25175139, 25174239, 28106770, 30269482, 28221458, 28794898, 29179922, 29302802, 29401106, 30023698, 30270293, 30433281, 31178753, 31211521, 31727617, 30272260, 25591990, 26280118, 26402998, 26501138, 27214006, 27541686, 28076802, 28109571, 28173159, 28180677, 28224261, 29253864, 29401320, 29999122, 30056645, 31211522, 30272263, 14360670, 14393438, 14418014, 14467166, 14491742, 14540894, 14573662, 14631006, 14680158, 14712926, 14753886, 14803145, 14819422, 14868574, 14901342, 14917726, 14925918, 14958686, 15024222, 15089758, 15114334, 15122526, 15147102, 15220830, 15269982, 15335518, 15343710, 15384670, 15417438, 15425630, 15433822, 15466590, 15482974, 15507550, 15573086, 15622238, 15695966, 15728734, 15794270, 15851614, 15933534, 15949918, 15958110, 15966302, 15974494, 16048222, 16064606, 16089182, 16162910, 16212179, 16228446, 16244830, 16293982, 16318558, 16375902, 16425054, 16441438, 16457822, 16466014, 16515166, 16540351, 16605278, 16679006, 16703582, 16711774, 16719966, 16728158, 16736350, 16744542, 16793694]
private def flatEdges_122 : Array Nat := #[16842846, 16859230, 16867422, 16883806, 16891998, 16900190, 16908382, 16924766, 16941150, 16957534, 16965726, 16973918, 16982110, 16990302, 16998494, 17023070, 17039454, 17047646, 17055838, 17072222, 17088606, 17096798, 17104990, 17113182, 17121374, 17145950, 17219678, 17268830, 17334366, 17342558, 17358942, 17367134, 17416286, 17424478, 17440862, 17457246, 17465438, 17473630, 17481822, 17490014, 17498206, 17506398, 17514590, 17522782, 17530974, 17539166, 17547358, 17558204, 17563742, 17571934, 17596510, 17612894, 17678430, 17694814, 17711198, 17719390, 17727582, 17735774, 17743966, 17752158, 17760350, 17768542, 17776734, 17784926, 17801310, 17842270, 17875038, 17891422, 17899614, 17907806, 17915998, 17924190, 17932382, 17948766, 17956958, 17967805, 17974205, 17981534, 17989726, 17997918, 18006110, 18016959, 18022494, 18030686, 18038878, 18047070, 18055262, 18066113, 18071646, 18079838, 18088030, 18104414, 18112606, 18120798, 18128990, 18138122, 18145374, 18164419, 18172612, 18186334, 18205381, 18210910, 18219102, 18227294, 18235486, 18260062, 18268254, 18276446, 18284638, 18292884, 18301022, 18309214, 18333790, 18341982, 18358366, 18366558, 18375210, 18385607, 18391134, 18401992, 18407518, 18415710, 18423902, 18432094, 18448478, 18456670, 18464862, 18475721]
private def flatEdges_123 : Array Nat := #[18481246, 18489438, 18497630, 18505822, 18533068, 18546782, 18565837, 18579550, 18604126, 18612318, 18623132, 18647760, 18661556, 18672339, 18677854, 18686046, 18694238, 18721492, 18737879, 18743390, 18751582, 18770648, 18787033, 18811635, 18900345, 18939929, 18956313, 19000054, 19022181, 19098359, 19210265, 19227514, 19316761, 19334010, 19416048, 19475192, 19507962, 19562853, 19605731, 19622653, 19678192, 19778302, 19917559, 19996986, 20120419, 20374395, 20856857, 20922725, 21833616, 21848421, 22389603, 22635388, 24029072, 24043877, 24282096, 24355130, 24898303, 25045760, 25094913, 25176838, 28106874, 28180677, 28224264, 18811107, 18014302, 18808857, 18811104, 18810233, 30474241, 30687233, 30998529, 31211521, 31490049, 31531009, 31612929, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272270, 31490049, 18997273, 19619865, 19996697, 22634521, 22708249, 24354841, 24895513, 25176847, 16539742, 17555550, 17563742, 18014302, 18473054, 18811664, 18997273, 25280530, 25591826, 26402834, 27541522, 27607058, 28221458, 29401106, 30270293, 19021849, 19619865, 19996697, 22634521, 22732825, 24354841, 24895513, 25176850, 16539742, 16605278, 17555550, 17571934, 18014302, 18473054, 18811667, 15024222, 18808857, 30433281, 30687233, 30998529, 31014913, 31211521]
private def flatEdges_124 : Array Nat := #[31531009, 31752193, 25485330, 25591826, 26402834, 27541522, 27680786, 28221458, 29401106, 29450258, 30272278, 19619865, 19996697, 22634521, 24354841, 24895513, 25176855, 16539742, 16679006, 17555550, 18014302, 18473054, 18811672, 15220830, 18808857, 30588929, 30687233, 30998529, 31064065, 31211521, 31531009, 31752193, 25591826, 26148882, 26402834, 27541522, 27852818, 28221458, 28393490, 29401106, 30272283, 19333145, 19619865, 19996697, 22634521, 22839321, 24354841, 24895513, 25176860, 16539742, 17555550, 18014302, 18473054, 18811677, 18809421, 18810754, 15573086, 18808857, 30687233, 30998529, 31137793, 31211521, 31358977, 31531009, 31752193, 25591826, 26402834, 26566674, 27541522, 28016658, 28221458, 28663826, 29401106, 30272290, 19619865, 19996697, 22634521, 24354841, 24895513, 25176867, 16539742, 17555550, 17596510, 18014302, 18473054, 18811684, 18810726, 18811639, 18810668, 16539742, 18809501, 30687233, 30998529, 31211521, 31531009, 31629313, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 29736978, 29810706, 30272298, 31531009, 19619865, 19996697, 22634521, 23052313, 23199769, 24354841, 24895513, 25176875, 16212062, 16375902, 16539742, 17555550, 17719390, 17768542, 18014302, 18473054, 18811692, 16539742, 18810233, 25591826, 25681938, 26402834]
private def flatEdges_125 : Array Nat := #[27541522, 28221458, 29360146, 29401106, 29745170, 30270293, 19505177, 19619865, 19996697, 22634521, 23060505, 24354841, 24895513, 25176879, 29360146, 16539742, 17555550, 17735774, 18014302, 18473054, 18811696, 19505177, 16539742, 18809875, 25591826, 26402834, 27435026, 27541522, 28221458, 29401106, 29786130, 30270293, 19619865, 19996697, 22388761, 22634521, 23126041, 24354841, 24895513, 25176883, 16539742, 17465438, 17555550, 17760350, 18014302, 18473054, 18811700, 16539742, 18811107, 30359553, 30384129, 30433281, 30466049, 30474241, 30539777, 30588929, 30605313, 30638081, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31105025, 31137793, 31154177, 31178753, 31211521, 31268865, 31399937, 31473665, 31490049, 31531009, 31604737, 31629313, 31686657, 31694849, 31727617, 31735809, 31752193, 31825921, 31858689, 31883265, 31907841, 31916033, 25280530, 25337874, 25485330, 25550866, 25591826, 25673746, 25681938, 25894930, 26148882, 26214418, 26263570, 26279954, 26370066, 26402834, 26443794, 26517522, 26566674, 26673170, 26705938, 26812434, 26976274, 27090962, 27213842, 27435026, 27541522, 27729938, 27942930, 28016658, 28049426, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28934162, 29212690, 29253650, 29302802, 29360146]
private def flatEdges_126 : Array Nat := #[29401106, 29450258, 29622290, 29696018, 29736978, 29810706, 29966354, 29982738, 30056466, 30236690, 30272311, 31490049, 31531010, 18997273, 19021849, 19226649, 19333145, 19415065, 19472409, 19505177, 19562521, 19619865, 19677209, 19775513, 19816473, 19947545, 19996697, 20062233, 20119577, 20217881, 20267033, 20340761, 20373529, 20480025, 20545561, 20922393, 21143577, 21291033, 21299225, 21610521, 21848089, 21864473, 22200345, 22315033, 22388761, 22634521, 22929433, 23019545, 23052313, 23101465, 23199769, 23568409, 23773209, 23830553, 23896089, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 24862745, 24887321, 24896372, 24911897, 24944665, 25010201, 25042969, 25092121, 25108505, 25176888, 28180498, 28221562, 29360146, 29401210, 16605278, 16679006, 16728158, 16736350, 16908382, 16941150, 16990302, 16998494, 17072222, 17088606, 17219678, 17457246, 17465438, 17481822, 17555550, 17678430, 17711198, 17719390, 17752158, 17768542, 17915998, 17948766, 17965150, 18014356, 18063454, 18137182, 18161758, 18292830, 18382942, 18399326, 18448478, 18473840, 18530670, 18620510, 18669662, 18694238, 18735198, 18811705, 18997273, 19505177, 19620730, 24895802, 25174909, 18809501, 17219678, 18809501, 17219678, 18808857, 30638081, 30687233, 30998529, 31088641, 31211521]
private def flatEdges_127 : Array Nat := #[31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272318, 19619865, 19996697, 20267033, 22634521, 24043545, 24354841, 24756249, 24895513, 25176895, 17555550, 17678430, 18014302, 18473054, 18811712, 18810646, 22388761, 22634521, 25175250, 18811715, 18810837, 18811436, 21520409, 21610521, 22315033, 22634521, 25174688, 18811719, 20660249, 20922393, 21504025, 21520409, 21544985, 21610521, 22200345, 22315033, 22388761, 22634521, 22929433, 23199769, 23568409, 25176020, 18811721, 21611504, 22635504, 25175061, 21659673, 22634521, 23199769, 25174301, 18811723, 18810716, 21733401, 22634521, 25174301, 18811726, 21766169, 22634521, 25174301, 18811728, 18810247, 27213842, 25176915, 18811732, 18810084, 21610521, 22634521, 25176038, 27541629, 18811735, 25176920, 18809611, 22077465, 22634521, 25175081, 18811739, 22110233, 22634521, 23568409, 25174301, 18811741, 18809900, 18810966, 25894930, 27090962, 27213842, 27435026, 27541522, 28868626, 28934162, 29810706, 20815897, 20922393, 21520409, 21610521, 22200345, 22315065, 22388761, 22634553, 23101465, 23199769, 23568409, 25176929, 27541524, 28180722, 18811746, 22315365, 22388761, 22634853, 25175630, 27541788, 18809862, 22349177, 22635897, 25176932, 18809512, 22487065, 22634521, 25174301, 18811751, 22560793]
private def flatEdges_128 : Array Nat := #[22634521, 25174301, 18811753, 22634521, 22732825, 25174301, 22634521, 22839321, 25174301, 21610521, 22634521, 22929433, 25174301, 22634521, 23035929, 23199769, 25174301, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 30236690, 20922393, 21258265, 21610521, 21659673, 22200345, 22315033, 22388761, 22634521, 23019545, 23035929, 23126041, 23199769, 23568409, 25176943, 22634521, 23289881, 23568409, 25174301, 22634521, 23347225, 25174301, 22634521, 23470105, 23568409, 25174301, 25894930, 27090962, 27213842, 27435026, 27541522, 28934162, 29024274, 29810706, 20922393, 21610521, 22110233, 22200345, 22315033, 22388761, 22634521, 23199769, 23289881, 23445529, 23470105, 23494681, 23568409, 23691289, 23773209, 25176948, 22634521, 23625753, 25174301, 22634521, 23568409, 23691289, 25174301, 22634521, 23568409, 23773209, 25174301, 25894930, 27541522, 30269441, 20922393, 22634521, 25176953, 30539777, 30687233, 30998529, 31211521, 31334401, 31531009, 31752193, 25591826, 25894930, 26402834, 27541522, 28221458, 28581906, 29401106, 30272379, 21258265, 22634521, 24354841, 24895513, 25176956, 21610521, 22200345, 22634521, 23199769, 25174742, 22634521, 25174826, 22634521, 25174604, 30687233, 30998529, 31178753, 31211521, 31383553, 31531009, 31752193, 25591826]
private def flatEdges_129 : Array Nat := #[26402834, 27541522, 28221458, 29401106, 30272385, 22634521, 22929433, 23896089, 24354841, 24674329, 24895513, 25176962, 30687233, 30998529, 31211521, 31399937, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 28860434, 28934162, 29401106, 30272388, 31211521, 22315033, 22388761, 22634521, 23093273, 23199769, 24354841, 24813593, 24862745, 24895513, 25176965, 22634521, 25174300, 25591826, 26402834, 27541522, 28180498, 28221458, 28868626, 29401106, 30270293, 22634521, 23101465, 24256537, 24354841, 24829977, 24895513, 25176968, 28180498, 25591826, 26402834, 27435026, 27541522, 28221458, 28893202, 29401106, 30270293, 22634521, 23126041, 24354841, 24854553, 24895513, 25176970, 22634521, 25174887, 22634521, 25174891, 30359553, 30433281, 30466049, 30474241, 30498817, 30539777, 30556161, 30588929, 30638081, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31105025, 31137793, 31178753, 31211521, 31268865, 31350785, 31375361, 31399937, 31473665, 31481857, 31490049, 31531009, 31629313, 31686657, 31727617, 31735809, 31752193, 31825921, 31858689, 31883265, 31891457, 31907841, 25280530, 25485330, 25550866, 25591826, 25673746, 25681938, 25714706, 25722898, 25894930, 26026002, 26148882, 26263570, 26279954, 26370066, 26402834, 26443794, 26517522]
private def flatEdges_130 : Array Nat := #[26566674, 26673170, 26705938, 26812434, 26976274, 27090962, 27213842, 27435026, 27541522, 27729938, 27942930, 28016658, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28598290, 28753938, 28794898, 28860434, 28934162, 28950546, 29212690, 29245458, 29253650, 29302802, 29360146, 29401106, 29450258, 29810706, 29966354, 30056466, 30236690, 30272398, 31490049, 31531010, 22708249, 22732825, 22839321, 22863897, 23019545, 23060505, 23093273, 23199769, 23216153, 23568409, 23691289, 23830553, 23896089, 24043545, 24240153, 24256537, 24281113, 24354841, 24559641, 24592409, 24608793, 24756249, 24805401, 24813593, 24846361, 24862745, 24887321, 24896372, 24911897, 24944665, 25010201, 25042969, 25075737, 25092121, 25176975, 28180498, 28221562, 29360146, 29401210, 30687233, 30998529, 31211521, 31399937, 31531009, 31629313, 31727617, 31735809, 31752193, 25591826, 26402834, 27541522, 28221458, 28934162, 29401106, 29810706, 30056466, 30236690, 30272401, 24354841, 24559641, 24862745, 24887321, 24895513, 25176978, 23568409, 25174034, 30687233, 30998529, 31211521, 31268865, 31408129, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 28344338, 29024274, 29401106, 30272405, 23691289, 23773209, 24354841, 24895513, 25176982, 24657945, 25174301, 24354841]
private def flatEdges_131 : Array Nat := #[25174610, 24756249, 25174301, 25894930, 26943506, 27090962, 27213842, 27435026, 27541522, 28934162, 29810706, 24657945, 25176987, 25174742, 25788434, 25894930, 27090962, 27213842, 27435026, 27541522, 28794898, 28934162, 29696018, 29810706, 25176990, 27213946, 27435026, 27541626, 27230226, 27541522, 25176992, 27246610, 27541522, 25176994, 27320338, 27541522, 25176996, 25175437, 27541522, 27607058, 25591826, 27541522, 30269441, 27541522, 27680786, 25894930, 27090962, 27213842, 27230226, 27435026, 27541522, 28934162, 29810706, 30539777, 30687233, 30998529, 31211521, 31531009, 31752193, 31801345, 26402834, 27541522, 28221458, 28581906, 29401106, 29564946, 30272427, 27541522, 27852818, 30687233, 30998529, 31211521, 31531009, 31752193, 31825921, 27213842, 27435026, 27541522, 27893778, 27942930, 28221458, 28786706, 28934162, 29401106, 29679634, 29810706, 30272430, 31752193, 27541522, 27910162, 28106770, 28221458, 28794898, 29302802, 29401106, 29696018, 30270293, 27541522, 30270477, 27541522, 30270310, 27541522, 27934738, 28221458, 28893202, 29401106, 29786130, 30270293, 30302209, 30359553, 30433281, 30466049, 30474241, 30539777, 30588929, 30638081, 30646273, 30687233, 30744577, 30826497, 30900225, 30941185, 30965761, 30998529, 31105025, 31137793, 31178753, 31186945]
private def flatEdges_132 : Array Nat := #[31211521, 31268865, 31399937, 31473665, 31490049, 31498241, 31531009, 31629313, 31686657, 31727617, 31752193, 31825921, 31858689, 31866881, 31883265, 31891457, 31907841, 31916033, 27607058, 27680786, 27729938, 27738130, 27852818, 27885586, 27893778, 27926546, 27942930, 27967506, 28016658, 28074002, 28106770, 28180498, 28221458, 28278802, 28344338, 28393490, 28663826, 28753938, 28786706, 28868626, 28934162, 29024274, 29212690, 29245458, 29253650, 29302802, 29360146, 29401106, 29450258, 29622290, 29679634, 29745170, 29810706, 29966354, 29982738, 30056466, 30236690, 30272436, 31490049, 31531010, 28934162, 29810706, 28663826, 28770322, 28934162, 28581906, 28753938, 28770322, 28893202, 28934162, 29810706, 30236690, 29024274, 30687233, 30998529, 31211521, 31399937, 31531009, 31752193, 31825921, 31883265, 31891457, 29212690, 29245458, 29401106, 29810706, 30056466, 30236690, 30272443, 29638674, 29810706, 29564946, 29622290, 29638674, 29786130, 29810706, 30236690, 30687233, 30998529, 31211521, 31531009, 31629313, 31752193, 31825921, 31907841, 31916033, 29966354, 29982738, 30056466, 30236690, 30272447, 30236690, 25283495, 25337874, 25414568, 25436970, 25488297, 25551133, 25594794, 25674013, 25682205, 25706514, 25714706, 25782335, 25788434, 25862162, 25897900, 26026002]
private def flatEdges_133 : Array Nat := #[26075154, 26151853, 26214418, 26263837, 26280608, 26370333, 26404049, 26444061, 26517789, 26566941, 26648594, 26656786, 26664978, 26673746, 26681362, 26698013, 26706205, 26812701, 26943506, 26976541, 27050002, 27093935, 27165653, 27216816, 27230226, 27246876, 27298737, 27321358, 27380658, 27386727, 27438003, 27484444, 27501582, 27517799, 27544501, 27607058, 27680786, 27852818, 27945910, 28019639, 28076984, 28108187, 28180722, 28224441, 28347322, 28426258, 28450834, 28581906, 28663826, 28756357, 28770322, 28786706, 28794898, 28860434, 28868626, 28893202, 28937148, 29024274, 29256637, 29304402, 29361383, 29404094, 29483026, 29564946, 29622768, 29638674, 29679634, 29696018, 29736978, 29745170, 29786130, 29813696, 30059457, 30236690, 27435026, 27541626, 28180498, 28221562, 29360146, 29401210, 28934266, 29810810, 18998544, 19024747, 19137107, 19227293, 19243787, 19275801, 19336044, 19417965, 19448587, 19475310, 19506468, 19562883, 19622768, 19677853, 19727227, 19778417, 19819378, 19874571, 19950451, 19999605, 20065142, 20122487, 20152915, 20220792, 20267677, 20299801, 20316185, 20340761, 20348953, 20357145, 20365337, 20376076, 20381721, 20389913, 20439065, 20455449, 20480025, 20497272, 20520985, 20548474, 20553753, 20561945, 20578329, 20611161, 20660249, 20791857]
private def flatEdges_134 : Array Nat := #[20815897, 20856857, 20925309, 21069849, 21143577, 21258265, 21267744, 21276745, 21284005, 21293950, 21300258, 21351295, 21449600, 21506253, 21522320, 21544985, 21613443, 21659673, 21733965, 21768404, 21848733, 21899476, 22004301, 22020987, 22079254, 22110233, 22203270, 22268807, 22317961, 22349177, 22391691, 22455673, 22473612, 22489312, 22538464, 22555533, 22563043, 22595811, 22637456, 22708249, 22732825, 22839321, 22929433, 23021859, 23035929, 23052313, 23060505, 23093273, 23101465, 23126041, 23202707, 23226454, 23289881, 23347225, 23448468, 23470105, 23494681, 23571351, 23625753, 23691289, 23773209, 23833496, 23896843, 23980953, 24003339, 24046490, 24134227, 24240907, 24257291, 24281867, 24357788, 24560395, 24657945, 24756249, 24865693, 24898463, 24914849, 24947619, 25011589, 25045925, 25095078, 25177026, 25862162, 25895034, 26370333, 26405827, 26673437, 27437684, 27544516, 28180722, 28224453, 29361383, 29404102, 27542393, 28222036, 22388761, 22635386, 23200634, 25177032, 24281113, 24355173, 24895802, 25174909, 25175452, 28934341, 27214006, 27542397, 28108187, 28224460, 8528489, 8544873, 8594025, 8610409, 8626793, 8634985, 8651369, 8659561, 8675945, 8694235, 8700521, 8708713, 8717622, 8741481, 8774249, 8798825, 8815209, 8831593, 8848140]
private def flatEdges_135 : Array Nat := #[8864361, 8923612, 8946281, 8954473, 8962739, 8970857, 8988552, 9003788, 9011817, 9020009, 9028201, 9060969, 9069161, 9077353, 9095102, 9110121, 9126505, 9143202, 9151081, 9159273, 9167465, 9185757, 9192041, 9250636, 9265769, 9299848, 9316454, 9323113, 9339497, 9355881, 9364073, 9380457, 9389960, 9396841, 9405033, 9413225, 9421417, 9429609, 9439713, 9445993, 9454185, 9462377, 9470569, 9480072, 9486953, 9495145, 9536418, 9577065, 9585257, 9593449, 9601641, 9611748, 9618025, 9626217, 9644518, 9658985, 9669095, 9675369, 9685481, 9691753, 9699945, 9708137, 9716329, 9775594, 9798249, 9822825, 9839209, 9847401, 9865710, 9873904, 9880169, 9890215, 9896553, 9904745, 9914871, 9921129, 9929321, 9937513, 9945705, 9953897, 9963943, 9972217, 9980410, 9986665, 10003049, 10011241, 10019433, 10028936, 10035817, 10044009, 10052364, 10076777, 10093161, 10109545, 10119591, 10125929, 10135432, 10142313, 10150505, 10158697, 10166889, 10175081, 10185211, 10191465, 10199657, 10207849, 10216041, 10224949, 10232425, 10240617, 10250749, 10257075, 10265193, 10273385, 10281577, 10289769, 10330729, 10338921, 10347829, 10355305, 10365438, 10371689, 10379955, 10388073, 10398207, 10404457, 10412649, 10420841]
private def flatEdges_136 : Array Nat := #[10429033, 10438496, 10445417, 10454325, 10463746, 10469993, 10478259, 10487957, 10496516, 10504473, 10512663, 10520853, 10527337, 10536800, 10545400, 10551913, 10562053, 10568297, 10578438, 10586637, 10594556, 10602336, 10610528, 10618720, 10626912, 10635796, 10643989, 10652182, 10660375, 10668568, 10676064, 10684955, 10692448, 10699369, 10708832, 10715753, 10733408, 10742300, 10756713, 10766176, 10774368, 10782560, 10791453, 10799089, 10805865, 10814773, 10823560, 10830441, 10838707, 10848798, 10895977, 10904169, 10928745, 10945845, 10954592, 10961513, 10969705, 10977897, 10987400, 10994355, 11010665, 11018857, 11027049, 11043433, 11060533, 11068009, 11076201, 11084393, 11093896, 11100851, 11108969, 11117161, 11125353, 11133619, 11143675, 11149929, 11158121, 11167029, 11174505, 11183961, 11192863, 11199081, 11207273, 11215465, 11225632, 11233825, 11242018, 11248921, 11258405, 11266598, 11274205, 11282234, 11289193, 11299367, 11306990, 11313769, 11321961, 11338345, 11346611, 11354729, 11364135, 11371113, 11387497, 11395763, 11405182, 11412073, 11422183, 11455016, 11477609, 11485801, 11493993, 11504169, 11512362, 11520555, 11528749, 11535669, 11543145, 11575913, 11584105, 11592297, 11600563, 11609992, 11641449, 11649641, 11657833, 11666025, 11682483, 11692542]
private def flatEdges_137 : Array Nat := #[11698793, 11706985, 11723369, 11758127, 11789621, 11797097, 11823044, 11864625, 11895401, 11921970, 11938355, 11954741, 12012089, 12159547, 12233276, 12298029, 12307005, 12315167, 12322762, 12330957, 12339746, 12347968, 12354153, 12363738, 12372518, 12380737, 12388907, 12397122, 12404718, 12411497, 12436073, 12462661, 12495433, 12569164, 12577357, 12608105, 12640873, 12659278, 12667472, 12724819, 12749399, 12823130, 12896861, 12946016, 12976745, 13036129, 13075049, 13083315, 13093218, 13100319, 13109146, 13142626, 13165161, 13199973, 13298280, 13312691, 13320809, 13330826, 13338431, 13363819, 13453934, 13460073, 13478518, 13544058, 13593214, 13625986, 13634179, 13675143, 13699723, 13724303, 13773459, 13863575, 13888155, 13912736, 13961892, 14052008, 14060203, 14084783, 14166707, 14199476, 14215864, 14273209, 14289594, 14305979, 14330633, 14360670, 14396170, 14420747, 14469900, 14491742, 14540894, 14576047, 14633739, 14680158, 14715661, 14753886, 14805777, 14819422, 14868574, 14904084, 14920469, 14925918, 14960535, 15026969, 15117082, 15122526, 15147102, 15223582, 15272735, 15338272, 15384670, 15434387, 15469345, 15484823, 15507550, 15575845, 15624998, 15695966, 15728734, 15797031, 15854367, 15936296, 15977257, 16050975, 16091949, 16165678, 16214833, 16228446]
private def flatEdges_138 : Array Nat := #[16247565, 16296754, 16320943, 16378677, 16427789, 16443823, 16460598, 16468746, 16517898, 16542522, 16605278, 16679006, 16730939, 16796456, 16911163, 16993084, 17075003, 17115965, 17121374, 17147793, 17222465, 17268830, 17337126, 17419074, 17460027, 17468228, 17484603, 17558341, 17678430, 17771334, 17842270, 17918779, 17967944, 18017098, 18066252, 18107213, 18139983, 18164561, 18271058, 18279253, 18287446, 18295641, 18303834, 18344794, 18385756, 18402142, 18451295, 18459488, 18475875, 18533221, 18623334, 18672488, 18738026, 18754394, 18811847, 18998544, 19506468, 19622857, 20374395, 20856857, 20922725, 22389603, 22637514, 24898507, 25177037, 14330287, 12345961, 14327902, 14330635, 30474241, 30687233, 30998529, 31211521, 31490049, 31531009, 31670273, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272466, 31490049, 18997273, 19619865, 19955737, 19996697, 22634521, 24354841, 24371225, 24895513, 25177043, 14803038, 16539742, 17555550, 17563742, 18014302, 18473054, 18811860, 18997273, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14330837, 14803038, 16539742, 18809501, 14329146, 9914791, 14327902, 13477728, 14327902, 14329108, 14329751, 14329203, 9314921, 14329146, 25591826, 25681938, 26402834, 27541522, 28221458, 29360146, 29401106]
private def flatEdges_139 : Array Nat := #[29949970, 30270293, 19505177, 19619865, 19832857, 19996697, 22634521, 24354841, 24526873, 24895513, 25177054, 29360146, 16212062, 16539742, 17555550, 17735774, 18014302, 18473054, 18811871, 19505177, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14330848, 16212062, 16539742, 18809501, 14330634, 25485330, 26148882, 26279954, 26402834, 26443794, 30270423, 23896089, 24256537, 25177059, 17072222, 17465438, 18137182, 18530670, 18811876, 26403101, 27541799, 22635437, 25177062, 10027625, 12748147, 13477469, 13722938, 14330853, 16540948, 18811879, 14330129, 18809723, 9822825, 18809537, 19996697, 24256537, 25174720, 10635183, 13477807, 14330859, 16541615, 19998769, 14328490, 14329194, 18810799, 10970976, 18810799, 19996697, 24256537, 25174720, 10970976, 14329154, 18811889, 14330095, 16891998, 18809537, 14330868, 14328490, 18473642, 18809156, 19996697, 24355129, 25174311, 14329146, 18811895, 13477479, 14329450, 17047646, 18809537, 14330874, 24896197, 25174720, 14329163, 18811900, 26403111, 30269734, 19996697, 25177086, 14329146, 18811903, 16891998, 17047646, 18809537, 26279954, 26403111, 19996697, 24256537, 24355129, 24896197, 25177090, 14330881, 16891998, 17047646, 17466730, 18473642, 18811907, 26403111, 19996697, 24355129, 25177093, 18811910, 18810240]
private def flatEdges_140 : Array Nat := #[18530628, 18810242, 24256869, 26403100, 18810195, 19996697, 24257913, 24356217, 25177098, 26279954, 30269441, 31490049, 24256537, 25177100, 28180498, 29360146, 25591826, 26402834, 27541522, 28180498, 28221458, 29196306, 29401106, 30270293, 24354841, 24543257, 24829977, 24895513, 25177102, 28180498, 25174383, 25174720, 26280058, 25176409, 26402834, 27213842, 27541522, 27910162, 28106770, 28221458, 29179922, 29302802, 29401106, 29933586, 30270293, 30270350, 25592512, 25895207, 26263867, 26283027, 26362727, 26370343, 26405908, 28074305, 28221761, 28327954, 29163538, 29212967, 29254084, 29401540, 29909010, 29966631, 19473728, 19562820, 19621221, 19726361, 19832857, 19955737, 19972121, 19999757, 20045849, 20054041, 20111385, 20201497, 20496409, 20922681, 22315332, 22635201, 23814468, 23873424, 23896377, 24240573, 24259599, 24281401, 24357904, 24510489, 24559929, 24898577, 24947730, 25093446, 25177109, 25175363, 16540994, 16893847, 16909626, 17049489, 17073466, 17466730, 17556802, 17968136, 18017288, 18122059, 18476041, 18533387, 18811926, 18999215, 19097519, 19507119, 19916719, 19996986, 24898583, 25175363, 18473642, 18811907, 22315332, 22634820, 24257291, 18811930, 25894930, 26673170, 27090962, 27213842, 27435026, 27541522, 28934162, 29024274, 29810706, 20373529]
private def flatEdges_141 : Array Nat := #[20545561, 20922393, 21610521, 22110233, 22200345, 22315033, 22388761, 22634521, 23199769, 23289881, 23445529, 23470105, 23494681, 23568409, 23691289, 23773209, 25177116, 24256537, 24355129, 24896197, 25177090, 25175442, 26280608, 25177120, 25895207, 26280608, 26404242, 19727227, 19999773, 20497272, 20545849, 20922681, 22315332, 22637598, 24257291, 24357919, 24898593, 25177122, 3449510, 3457702, 3465894, 3474086, 3490470, 3498662, 3506854, 3515046, 3523238, 3532948, 3556006, 3572390, 3580582, 3589965, 3605919, 3664022, 3688599, 3703462, 3711654, 3719846, 3737753, 3744422, 3752614, 3760806, 3777190, 3803294, 3809958, 3818150, 3826342, 3834534, 3844271, 3850918, 3859110, 3867302, 3875494, 3883686, 3891878, 3900070, 3908262, 3916454, 3925927, 3934385, 3942031, 3949222, 3973798, 3981990, 3990182, 3999923, 4006566, 4016310, 4022950, 4031142, 4039334, 4047526, 4055718, 4063910, 4073655, 4081848, 4090041, 4098239, 4106432, 4114617, 4122809, 4129446, 4155577, 4163769, 4171407, 4180163, 4188344, 4196550, 4204744, 4212939, 4221132, 4227750, 4237519, 4245688, 4253327, 4262097, 4285165, 4303059, 4310871, 4318994, 4343745, 4360221, 4384159, 4401366, 4440742, 4490655, 4516056, 4565212]
private def flatEdges_142 : Array Nat := #[4606175, 4663522, 4696293, 4729079, 4745465, 4778235, 4843773, 4917504, 4966658, 4991236, 5032121, 5064889, 5081349, 5089544, 5130506, 5228820, 5415590, 5441814, 5458200, 5482778, 5531935, 5712166, 5735078, 5826856, 5849766, 5867818, 5876012, 5916974, 5957939, 6031669, 6121657, 6236471, 6283942, 6326584, 6334649, 6392121, 6441278, 6572216, 6578854, 6596451, 6613312, 6695234, 6736199, 6809929, 6867275, 6941005, 6998351, 7047505, 7121234, 7178580, 7186285, 7193254, 7201446, 7209638, 7217830, 7227741, 7234214, 7242406, 7250598, 7258790, 7266982, 7276897, 7283366, 7291558, 7299750, 7316134, 7340710, 7350627, 7358483, 7367016, 7389862, 7407981, 7416177, 7430822, 7448949, 7456953, 7463590, 7488166, 7514486, 7530873, 7579573, 7604608, 7784841, 7807654, 7832230, 7840422, 7850379, 7858576, 7873190, 7883153, 7889574, 7897766, 7915922, 7922342, 8055195, 8077990, 8094374, 8186277, 8192678, 8200870, 8209062, 8217254, 8235442, 8250022, 8268215, 8274598, 8299174, 8307366, 8317368, 8341953, 8358339, 8366537, 8372902, 8381094, 8390273, 8415694, 8432084, 8438438, 8446733, 8464853, 8481242, 8506318, 8596431, 8629200, 8653777, 8694742, 8719319, 8801240]
private def flatEdges_143 : Array Nat := #[8965081, 8989658, 9071579, 9096154, 9186268, 9300957, 9317345, 9391063, 9423842, 9440232, 9481180, 9538537, 9612266, 9825240, 9915372, 9980909, 10030062, 10497007, 10587120, 10636274, 10685423, 10791919, 10969705, 10988531, 11224673, 11258869, 11938806, 12012536, 12307449, 12348411, 12495855, 12667901, 12749824, 13478916, 13724679, 13913071, 13962223, 14085103, 14216175, 14330904, 14805999, 14904303, 15027183, 15223791, 15576047, 15797231, 16092143, 16215023, 16378863, 16542745, 17222639, 18476059, 18811939, 7226022, 8506321, 8505454, 8184486, 8506331, 29401106, 30269443, 25177128, 18811945, 14330922, 8506411, 14328417, 19563055, 25174145, 25591826, 29302802, 18811950, 22635105, 25592093, 9915437, 10634677, 12494261, 13477301, 14330927, 16541109, 18811952, 19997281, 18811954, 4728827, 8506417, 14330931, 14329259, 8506421, 14328191, 8506423, 8504766, 4727514, 6392121, 8504766, 19562521, 19619972, 24895862, 25175499, 9912930, 14328515, 18473344, 18811963, 25592103, 19997282, 25177149, 6391993, 6440403, 8506428, 18811966, 22635106, 25174625, 8504766, 14329278, 18811968, 13477728, 14327902, 18808857, 8186041, 8506434, 25591826, 30269443, 25177156, 14328179, 18811973, 8506438, 9912930, 18809442, 8506440, 9167465, 14328191]
private def flatEdges_144 : Array Nat := #[8506442, 9167465, 14328515, 8506444, 14329278, 9167465, 9388691, 14328515, 8506447, 14329745, 19619865, 25174147, 18811986, 14330963, 16539742, 18810572, 14330965, 16539742, 19415065, 19562521, 20217881, 25174145, 16375902, 18811991, 13476275, 14330968, 16375902, 16540019, 19562521, 25174034, 18811994, 14330971, 25591826, 29302802, 18809179, 19562521, 25177181, 25592093, 10633826, 12493410, 13476450, 14330974, 16540258, 22635106, 25177183, 14329316, 16539742, 18808857, 10792034, 18809442, 19562521, 25177181, 10789523, 14328515, 18812004, 14328467, 16539742, 18809442, 11600563, 14328192, 11600489, 14328515, 13477728, 14329751, 15966302, 15966302, 18809206, 13479018, 14330987, 15966302, 18809179, 14330989, 16539742, 18809442, 14330989, 15966302, 16377549, 18473344, 18811963, 19619972, 25175534, 18812017, 19398681, 19562521, 25174145, 18812019, 19398681, 19562553, 25174145, 18812021, 19562853, 18808895, 19619972, 19562521, 25174147, 25591826, 26402834, 27541522, 28180498, 28221458, 29401106, 30048274, 30270293, 19619865, 19996697, 22315033, 22634521, 23101465, 24256537, 24354841, 24543257, 24895513, 25177209, 28180498, 25175514, 25174145, 29302906, 29302802, 29401106, 25177213, 29401959, 29302802, 30269441, 31490049, 29302802, 30269443, 29401106, 29696018]
private def flatEdges_145 : Array Nat := #[29933586, 30023698, 30270293, 31752193, 31490049, 31531009, 30272642, 31490049, 31531010, 25595007, 26280065, 26402945, 27213953, 27541633, 28074042, 28106881, 28221816, 28262418, 29256832, 29305985, 29360259, 29404291, 30007314, 30056579, 30474241, 31490049, 31531010, 30272645, 31490049, 31531010, 19400592, 19415172, 19475576, 19505284, 19565690, 19623035, 19997046, 22634870, 24355190, 24898684, 25095294, 25177220, 25593044, 29302906, 29360259, 29404294, 31211523, 28221571, 30272648, 25177225, 25591990, 28106881, 15968145, 15974771, 16377549, 16540355, 17556163, 17968244, 18017396, 18055552, 18170466, 18366847, 18476150, 18530914, 18672759, 18812039, 18997858, 19508293, 19562853, 19623050, 24897105, 25177227, 25591826, 29401106, 19619865, 25177229, 18812046, 18473344, 18811963, 19562883, 18812049, 22634628, 23199876, 25175628, 24895862, 25175499, 25175667, 25894930, 26673170, 27090962, 27213842, 27230226, 27435026, 27541522, 28934162, 29810706, 29810819, 25412193, 25436769, 25595030, 27213953, 27543110, 29304402, 29404311, 19562883, 19623059, 20374114, 20546146, 20922978, 21348962, 21611106, 21766754, 21897826, 22200930, 22315618, 22389346, 22637716, 23200354, 23568994, 24898709, 25177240, 9170001, 9186388, 9391190, 9440345, 9677916, 9915488, 9979373]
private def flatEdges_146 : Array Nat := #[10136673, 10497123, 10585534, 10636389, 10683838, 10792038, 11226215, 11258984, 11412973, 11603049, 11610222, 12010942, 12307564, 12348526, 12461502, 12495983, 12567998, 12748222, 12821950, 13141438, 13323319, 13479024, 13624766, 13723070, 13911486, 14085234, 14214590, 14331020, 14804414, 14902718, 15025598, 15222206, 15574462, 16090558, 16213438, 16379023, 16542864, 17221054, 18476178, 18812057, 19997282, 14331035, 18812059, 19996697, 24256537, 25177181, 25592512, 26280065, 19565726, 19999903, 24257122, 24897125, 25177248, 18474595, 18812065, 22635106, 23568994, 25177183, 19999907, 1655, 9847, 18039, 26232, 34425, 42615, 50813, 58999, 67191, 75383, 83584, 91767, 99959, 108162, 116345, 124535, 132741, 140919, 149111, 157303, 165495, 173687, 181896, 190094, 198263, 206455, 214672, 222841, 231033, 247415, 255635, 263799, 271991, 280183, 288375, 296567, 304793, 312951, 321143, 329335, 337563, 345719, 353911, 362103, 370295, 378487, 386679, 394871, 403101, 411255, 419447, 427639, 435831, 444023, 452215, 460448, 468599, 476791, 485021, 493175, 501367, 509602, 517751, 525943, 534135, 542327, 550519, 558758, 566903]
private def flatEdges_147 : Array Nat := #[575095, 583287, 591530, 599671, 607863, 624249, 632464, 640656, 648823, 657015, 665289, 673399, 681679, 689783, 697986, 706167, 714359, 722551, 730836, 738936, 747127, 755319, 763511, 771846, 788087, 796279, 804471, 812811, 821004, 829201, 837395, 845589, 886553, 927516, 935543, 943735, 951927, 960119, 968311, 976697, 984892, 992887, 1001278, 1009271, 1017463, 1025655, 1042039, 1066615, 1099383, 1107777, 1115974, 1124171, 1140343, 1148535, 1156727, 1164919, 1173326, 1181328, 1189715, 1197836, 1214294, 1222488, 1230613, 1255259, 1271647, 1295993, 1312610, 1353335, 1402724, 1419113, 1460076, 1468270, 1476215, 1484407, 1492599, 1500791, 1509242, 1517175, 1525367, 1533559, 1541751, 1549943, 1558397, 1566327, 1574519, 1582711, 1599095, 1623671, 1632128, 1640321, 1648519, 1672823, 1681290, 1697679, 1713783, 1730451, 1738359, 1746551, 1755030, 1762935, 1771127, 1787801, 1803895, 1812380, 1820577, 1828774, 1836663, 1844855, 1853047, 1861240, 1869431, 1877624, 1885815, 1894008, 1902505, 1910391, 1918890, 1926990, 1935281, 1943478, 1951675, 1959869, 1967735, 1975927, 1984119, 2000503, 2009002, 2017216]
private def flatEdges_148 : Array Nat := #[2025079, 2033271, 2041464, 2049655, 2058178, 2066371, 2074231, 2082423, 2090615, 2107334, 2123721, 2131907, 2140108, 2148303, 2156497, 2164697, 2172892, 2180727, 2189279, 2197475, 2205669, 2213869, 2222064, 2229879, 2254455, 2279411, 2312188, 2385918, 2394113, 2426487, 2451063, 2459255, 2467754, 2475639, 2484227, 2492024, 2516599, 2524791, 2541574, 2549769, 2557559, 2565751, 2573943, 2582135, 2590738, 2598519, 2606711, 2614903, 2623095, 2631700, 2639900, 2647671, 2655863, 2664055, 2680862, 2688631, 2697248, 2705015, 2713635, 2721399, 2730023, 2746412, 2762359, 2779184, 2786935, 2795127, 2803767, 2811511, 2819703, 2827895, 2836087, 2844730, 2852471, 2861118, 2868855, 2877047, 2885239, 2901625, 2926659, 2951238, 2967624, 2975820, 2984014, 2992209, 3000402, 3049557, 3074137, 3090039, 3098715, 3106423, 3115102, 3122807, 3130999, 3139216, 3147887, 3155575, 3164274, 3171961, 3188343, 3197045, 3204727, 3212919, 3221111, 3229303, 3237495, 3245687, 3253879, 3262584, 3270263, 3278455, 3286647, 3295356, 3303031, 3311223, 3319415, 3327632, 3335799, 3344518, 3352183, 3360376, 3385484, 3401874, 3427364, 3501093, 3533862, 3722279, 3738668, 3845172]
private def flatEdges_149 : Array Nat := #[3927094, 3935288, 4099129, 4197433, 4402233, 4566074, 4729919, 5229633, 5532729, 5958713, 6392899, 6442055, 6736969, 7179339, 7228493, 7416910, 7605305, 7842872, 8186960, 8236110, 8506522, 8694862, 9317454, 9915548, 10636445, 12496029, 13479069, 14331042, 16542877, 18812068, 976503, 1508983, 2590327, 3424934, 8506338, 3427495, 976503, 3427365, 14330636, 8506538, 3427499, 7226022, 8503913, 665207, 1508983, 3427501, 8505063, 3427503, 773296, 3424934, 8506319, 3427506, 30998529, 30272692, 25177269, 18812086, 14331063, 8506552, 3427513, 8506320, 665207, 2164343, 3427515, 8506321, 665207, 2590327, 3427517, 14330637, 8506559, 3427520, 8505227, 30474241, 30687233, 30998529, 31211521, 31490049, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272707, 31490049, 18997273, 19619865, 19996697, 22634521, 24354841, 24895513, 25177284, 29401106, 14803038, 16539742, 17555550, 18014302, 18473054, 18812101, 18997273, 8692329, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331078, 14803038, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506567, 8692329, 14330863, 25177229, 29401106, 18812105, 14331082, 773296, 976503, 1508983, 2164343, 2590327, 3147383]
private def flatEdges_150 : Array Nat := #[3427528, 8506571, 25174541, 30269441, 18812109, 14331086, 8506575, 14328340, 18809358, 8506577, 18809358, 25174541, 14331091, 25281037, 25592333, 26403341, 27542029, 28221965, 29401613, 30270293, 30687233, 30998529, 31211521, 31531009, 31752193, 19022350, 19620366, 19997198, 22635022, 24355342, 24896014, 25177301, 14901780, 16540180, 17555988, 18014740, 18473492, 18812118, 27542029, 22635022, 25177304, 8718055, 9438951, 9915604, 10636497, 11257575, 12347111, 13479121, 14331095, 14901780, 16540180, 18812121, 19997198, 18812123, 3533999, 3845328, 4730066, 7228591, 8187055, 8506586, 14331100, 25592333, 25177310, 18812127, 14331104, 978096, 1510576, 2165936, 2591920, 3148976, 3427549, 8506593, 11256425, 14327902, 4729017, 8506595, 976503, 3427556, 976503, 3427367, 8505184, 14327902, 18808857, 8503913, 14327902, 25485330, 25591826, 26402834, 27541522, 28221458, 29401106, 29450258, 30270304, 19619865, 19996697, 22634521, 24354841, 24895513, 25177321, 15024222, 16539742, 17555550, 18014302, 18473812, 18812138, 19619865, 24354841, 25174141, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331115, 15024222, 16539742, 18809501, 19996697, 24354841, 25174622, 18812141, 3736230, 3845314, 4730087, 7226022, 8187112, 8506604]
private def flatEdges_151 : Array Nat := #[9437801, 14331118, 1508983, 2164343, 2590327, 3147383, 3427567, 8506446, 14330690, 8506609, 3427570, 4729017, 8503913, 1508983, 2164343, 3427572, 8184486, 8503913, 1508983, 3147383, 3427574, 30588929, 30687233, 30998529, 31211521, 31531009, 31752193, 25591826, 26148882, 26402834, 27541522, 28221458, 28393490, 29401106, 30272760, 19333145, 19619865, 19996697, 22634521, 24354841, 24895513, 25177337, 15220830, 16539742, 17555550, 18014302, 18473054, 18812154, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331131, 15220830, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506620, 9437801, 14330863, 9437801, 14329278, 2164343, 2590327, 3147383, 3427581, 8506622, 14330655, 8506624, 3427585, 14330656, 8506627, 3427588, 3845314, 8503913, 3427590, 8506328, 3427592, 14330662, 8506634, 3427595, 10635104, 14327902, 8506637, 3427598, 18809427, 14331152, 18809427, 8506641, 3427602, 8506595, 2164343, 2590327, 3427604, 8506329, 2164343, 3147383, 3427606, 30687233, 30941185, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 26705938, 26976274, 27541522, 28221458, 29401106, 30272792, 19226649, 19619865, 19996697, 22634521, 24354841, 24895513, 25177369, 16539742, 17555550, 18014302, 18473054]
private def flatEdges_152 : Array Nat := #[18812186, 8987241, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331163, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506652, 14330863, 14330991, 2590327, 3147383, 3427613, 8506654, 14331152, 18809611, 8506656, 3427617, 14328456, 18809391, 8506659, 3845412, 8505184, 3427621, 17555550, 18808857, 14331175, 8506664, 3427625, 8506331, 2590327, 3147383, 3427627, 30687233, 30998529, 31137793, 31211521, 31531009, 31752193, 25591826, 26402834, 26566674, 27541522, 28016658, 28221458, 29401106, 30272813, 19619865, 19996697, 22634521, 24354841, 24895513, 25177390, 15573086, 16539742, 17555550, 18014302, 18473054, 18812207, 19619865, 9093737, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331184, 15573086, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506673, 14330863, 19619865, 25174625, 18812211, 14331188, 3147383, 3427634, 8506677, 9437801, 14327902, 8506679, 3427640, 14330663, 8506682, 14330863, 3427643, 8506345, 3427645, 14330664, 8506687, 3427648, 25591826, 25681938, 26402834, 27541522, 28221458, 29360146, 29401106, 30270293, 31531009, 19505177, 19619865, 19996697, 22634521, 24354841, 24895513, 25177410, 29360146, 16212062, 16539742, 17555550, 18014302, 18473054, 18812227]
private def flatEdges_153 : Array Nat := #[19505177, 9314921, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331204, 16212062, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506693, 9314921, 14330863, 18811973, 14331207, 3427654, 8506696, 18809391, 25174034, 30269441, 14331210, 30359553, 30687233, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272844, 19620399, 19677743, 19997231, 22635055, 24355375, 24896047, 25177421, 25591826, 26402834, 27541522, 28221458, 29401106, 30272844, 16540296, 16728712, 17556104, 18014856, 18473608, 18812238, 22635055, 25174301, 27541522, 9439115, 9480075, 9915723, 10636579, 11257739, 12347275, 13479203, 14331215, 16540296, 18812240, 19997231, 18812242, 3927234, 4730148, 7228610, 8187074, 8506705, 14331219, 8506449, 10635104, 14327902, 18808857, 8506710, 14330129, 18809720, 8506712, 4729017, 7226022, 8506320, 4729017, 8186041, 8506434, 14328660, 18808857, 25174034, 25591826, 25894930, 26402834, 27541522, 28221458, 29401106, 30270669, 19619865, 19996697, 20545561, 20922393, 22634521, 24354841, 24895513, 25177437, 16539742, 17555550, 18014302, 18473054, 18812254, 9439072, 9915740, 10635104, 11257696, 12347232, 13477728, 14331231, 16539742, 17555550, 18014302, 18473054, 18812254]
private def flatEdges_154 : Array Nat := #[17555550, 18810328, 6441145, 7227577, 8186041, 8506720, 14331233, 18810328, 8506712, 14330129, 18809720, 14330978, 16539742, 18808857, 8506724, 9439072, 14327902, 18808857, 8506726, 9915740, 14327902, 18808857, 8506728, 7226022, 8184486, 8506449, 30638081, 30687233, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272875, 19619865, 19996697, 20267033, 22634521, 24043545, 24354841, 24895513, 25177452, 26402834, 16539742, 17219678, 17555550, 18014302, 18473054, 18812269, 9183849, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331246, 16539742, 17219678, 18809501, 19996697, 25174622, 18812272, 8184486, 8506735, 14331249, 18811092, 14331251, 8506740, 25591826, 26370066, 26402834, 27541522, 28221458, 29401106, 30270293, 30687233, 19619865, 19996697, 20062233, 22634521, 24281113, 24354841, 24895513, 25177462, 16539742, 17481822, 17555550, 18014302, 18473054, 18812279, 9388649, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331256, 16539742, 18809501, 18810328, 8506745, 14331258, 8506319, 14330287, 30687233, 30998529, 31211521, 31531009, 31686657, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 29966354, 30272893, 19619865, 19816473, 19996697, 22634521, 24354841]
private def flatEdges_155 : Array Nat := #[24559641, 24895513, 25177470, 16539742, 17555550, 17768542, 18014302, 18473054, 18812287, 9914791, 10635104, 11256425, 12345961, 13477728, 14331264, 16539742, 18809501, 30687233, 30744577, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 26517522, 27541522, 28221458, 29401106, 30272898, 19619865, 19996697, 22634521, 24354841, 24895513, 25177475, 16540500, 17556308, 17916756, 18015060, 18473812, 18812292, 19619865, 19996697, 22634521, 24354841, 24895513, 25177475, 10029479, 10135975, 10636636, 11258279, 12347815, 13479260, 14331269, 16540500, 18809501, 22634521, 25174301, 30687233, 30826497, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 26673170, 27541522, 28221458, 29401106, 30272903, 19619865, 19996697, 20373529, 22634521, 24354841, 24895513, 25177480, 16539742, 17555550, 18014302, 18473054, 18812297, 10790752, 10987360, 11257696, 12347232, 13477728, 14331274, 16539742, 17555550, 18014302, 18473054, 18812297, 11256425, 12345961, 14330635, 11256425, 13477728, 14329751, 30687233, 30900225, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 26812434, 27541522, 28221458, 29401106, 30272910, 19619865, 19996697, 22634521, 24354841, 24895513, 25177487, 16539742, 16908382, 17555550, 18014302, 18473054, 18812304, 22634521, 11608681]
private def flatEdges_156 : Array Nat := #[12345961, 13477728, 14331281, 16539742, 18809501, 14330978, 16539742, 14330664, 18810668, 12345961, 13477728, 14329745, 30687233, 30965761, 30998529, 31211521, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272918, 19619865, 19996697, 21848089, 22634521, 24354841, 24895513, 25177495, 27541522, 15974494, 16539742, 17072222, 17555550, 18014302, 18473054, 18812312, 13477728, 14331289, 16539742, 18809501, 14331251, 18811092, 14330655, 18809421, 25591826, 26402834, 27435026, 27541522, 28221458, 29401106, 30270293, 30998529, 19619865, 19996697, 22388761, 22634521, 24354841, 24895513, 25177501, 16375902, 16539742, 17465438, 17555550, 18014302, 18473054, 18812318, 25591826, 26402834, 27435026, 27541522, 28221458, 29401106, 30270293, 19619865, 19996697, 22388761, 22634521, 24354841, 24895513, 25177504, 14331295, 16375902, 16539742, 17465438, 17555550, 18014302, 18473054, 18812321, 14330637, 18810233, 14330287, 18809875, 14330636, 18811104, 14330634, 18811107, 25591826, 26402834, 27541522, 28221458, 29401106, 29810706, 30272298, 19619865, 19996697, 22634521, 23199769, 24354841, 24895513, 25177511, 17555550, 17768542, 18014302, 18473054, 18812328, 30687233, 30998529, 31105025, 31211521, 31531009, 31752193, 25591826, 26402834, 27541522, 27942930]
private def flatEdges_157 : Array Nat := #[28221458, 29401106, 30272938, 19619865, 19996697, 22634521, 24354841, 24862745, 24895513, 25177515, 17768542, 18014302, 18473054, 18812332, 18014302, 18473054, 18810768, 30687233, 30998529, 31178753, 31211521, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30272943, 19415065, 19619865, 19996697, 21610521, 22634521, 23896089, 24354841, 24895513, 25177520, 28221458, 18473054, 18812337, 25174141, 25591826, 26402834, 27541522, 28180498, 28221458, 29401106, 30270293, 31211521, 19562521, 19619865, 19996697, 22315033, 22634521, 24256537, 24354841, 24895513, 25177523, 28180498, 18812340, 25174213, 30687233, 30998529, 31211521, 31531009, 31727617, 31752193, 25591826, 26402834, 27541522, 28221458, 29401106, 30056466, 30272950, 19996697, 22634521, 23199769, 24354841, 24559641, 24895513, 25177527, 30687233, 30998529, 31211521, 31268865, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 28344338, 29401106, 30272953, 20119577, 20217881, 22634521, 23568409, 24354841, 24895513, 25177530, 25591826, 26402834, 27541522, 28221458, 28934162, 29401106, 30272388, 23199769, 24354841, 24862745, 24895513, 25177532, 30687233, 30998529, 31211521, 31473665, 31531009, 31752193, 25591826, 26402834, 27541522, 28221458, 29212690, 29401106, 30272958, 24559641]
private def flatEdges_158 : Array Nat := #[24862745, 24895513, 25177535, 25591826, 26279954, 26402834, 27213842, 27541522, 28106770, 28221458, 29302802, 29401106, 30270293, 31752193, 25177537, 30269442, 30466049, 30687233, 30998529, 31211521, 31531009, 31752193, 25673746, 26402834, 26443794, 27541522, 27729938, 28221458, 28278802, 29401106, 30272963, 30687233, 30998529, 31211521, 31531009, 31752193, 31858689, 27541522, 27942930, 28221458, 29212690, 29401106, 29966354, 30272965, 27942930, 28221458, 28934162, 29401106, 29810706, 30272430, 30687233, 30998529, 31211521, 31531009, 31752193, 31883265, 28934162, 29212690, 29401106, 30056466, 30272968, 30687233, 30998529, 31211521, 31531009, 31752193, 31907841, 29810706, 29966354, 30056466, 30272970, 31105025, 31211521, 31399937, 31531009, 31629313, 31752193, 31825921, 31399937, 31473665, 31531009, 31727617, 31752193, 31883265, 31629313, 31686657, 31727617, 31752193, 31907841, 31825921, 31858689, 31883265, 31907841, 30359553, 30433281, 30466049, 30474241, 30539777, 30588929, 30638081, 30689523, 30744577, 30826497, 30900225, 30941185, 30965761, 31002060, 31105025, 31137793, 31178753, 31215053, 31268865, 31399937, 31473665, 31490049, 31534542, 31629313, 31686657, 31727617, 31755727, 31825921, 31858689, 31883265, 31907841, 25280530, 25485330, 25551658, 25595332]
private def flatEdges_159 : Array Nat := #[25673746, 25681938, 25894930, 26148882, 26264140, 26279954, 26370066, 26406342, 26443794, 26517522, 26566674, 26673170, 26705938, 26812434, 26976274, 27091538, 27213842, 27435026, 27545031, 27729938, 27942930, 28016658, 28075877, 28106770, 28180498, 28224969, 28278802, 28344338, 28393490, 28934162, 29212690, 29254478, 29302802, 29360146, 29404619, 29450258, 29810706, 29966354, 30056466, 30272976, 31490049, 31531010, 18997273, 19021849, 19226649, 19333145, 19415065, 19474306, 19505177, 19562521, 19623352, 19677209, 19778295, 19816473, 19950327, 20000187, 20062233, 20119577, 20217881, 20267033, 20373529, 20545561, 20922393, 21291896, 21610521, 21848089, 22201208, 22315033, 22388761, 22638013, 23199769, 23568409, 23832364, 23896089, 24043545, 24241964, 24256537, 24281113, 24358336, 24559641, 24862745, 24899010, 24914132, 24946041, 25013430, 25043987, 25094368, 25177553, 28180498, 28221562, 29360146, 29401210, 14803038, 14901342, 15024222, 15220830, 15573086, 15974494, 16092258, 16212062, 16375902, 16543145, 16728158, 16908382, 16993575, 17072222, 17219678, 17460519, 17465438, 17481822, 17558957, 17768542, 17915998, 17968558, 18017714, 18066208, 18139935, 18165107, 18296080, 18385730, 18402087, 18476469, 18532594, 18623671, 18672396, 18737930, 18812370, 18997273]
private def flatEdges_160 : Array Nat := #[19505177, 19620730, 24895802, 25174909, 18810123, 25592093, 25894930, 26403101, 26673170, 27091538, 27213842, 27435026, 27545031, 28222036, 28934162, 29401520, 29810706, 19620882, 19998769, 20373529, 20545561, 20922393, 21291899, 21610521, 22201208, 22315033, 22388761, 22638013, 23199769, 23568409, 24355595, 24896901, 25177557, 8692329, 8716905, 8987241, 9093737, 9183849, 9301303, 9314921, 9388649, 9440641, 9478761, 9612248, 9669891, 9866200, 9915782, 9980891, 10027625, 10134121, 10185681, 10251533, 10366248, 10464525, 10497380, 10587478, 10636683, 10685506, 10790752, 10824656, 10986089, 11095267, 11144588, 11226509, 11259282, 11365672, 11422979, 11529619, 11608681, 11693370, 12012948, 12307861, 12348826, 12397971, 12496283, 12750236, 13110538, 13339889, 13479330, 13725091, 13913508, 14085541, 14216614, 14331347, 14803038, 14901342, 15024222, 15220830, 15573086, 16092258, 16212062, 16375902, 16543145, 17219678, 17558331, 18017748, 18295642, 18475878, 18812374, 19996697, 25174859, 18812376, 14331353, 18810799, 19996697, 14331355, 14330863, 18810799, 14330863, 18812062, 19621807, 19777455, 19949487, 20000187, 24256537, 24355129, 24896197, 25177090, 16542703, 17558511, 18017263, 18402287, 18476511, 18812384, 19998769, 3531430, 3736230, 3804422]
private def flatEdges_161 : Array Nat := #[3845460, 3924646, 3935573, 4001088, 4099415, 4197721, 4304218, 4566363, 4730210, 5229923, 5533029, 5959015, 6441145, 6737257, 7179626, 7228786, 7277880, 7367947, 7409013, 7605522, 7859442, 7884040, 8187259, 8236412, 8318137, 8367275, 8432807, 8506839, 8692329, 9314921, 9440730, 9915868, 10636765, 11259358, 11693534, 12348894, 13479389, 14331361, 16542703, 18812386, 25174625, 25591826, 18812388, 14331365, 8506854, 14329278, 18809442, 8506856, 8506446, 18809442, 25174625, 14331371, 19562521, 25174625, 18812397, 25551457, 25595332, 29302802, 29401219, 19562521, 19622981, 19997282, 22635106, 24355426, 24898719, 24912482, 25177583, 16541118, 17556926, 18015678, 18163134, 18476526, 18812400, 22635106, 25177183, 9440334, 9915884, 10636776, 11258958, 12348494, 12496360, 13479400, 14331377, 16541118, 18812402, 52390, 85160, 134313, 183468, 257198, 306353, 339123, 404666, 462012, 486577, 511166, 560305, 593089, 666828, 683185, 732337, 773346, 830693, 928998, 978160, 1109235, 1215733, 1461495, 1510655, 1559810, 1649925, 1682695, 1756425, 1813772, 1903887, 1936659, 2018581, 2125079, 2166047, 2215202, 2313510, 2485546, 2542892, 2592054, 2641164, 2714937, 2731271, 2805052]
private def flatEdges_162 : Array Nat := #[2845954, 2993470, 3116353, 3149129, 3165447, 3198145, 3263674, 3296435, 3345576, 3427811, 3845607, 4730345, 7228906, 7409130, 8187370, 8506867, 14331037, 25591826, 26402834, 27541522, 28221458, 29401106, 30270293, 19619865, 19996697, 22634521, 24354841, 24895513, 25177589, 16539742, 17555550, 18014302, 18473054, 18812406, 9437801, 9914791, 10635104, 11256425, 12345961, 13477728, 14331383, 16539742, 18809501, 3845314, 4729017, 7226022, 8184486, 8506872, 14330863, 665207, 773296, 976503, 1508983, 2164343, 2590327, 3147383, 3427833, 8506446]
def flatEdges : Array (Array Nat) := #[flatEdges_0, flatEdges_1, flatEdges_2, flatEdges_3, flatEdges_4, flatEdges_5, flatEdges_6, flatEdges_7, flatEdges_8, flatEdges_9, flatEdges_10, flatEdges_11, flatEdges_12, flatEdges_13, flatEdges_14, flatEdges_15, flatEdges_16, flatEdges_17, flatEdges_18, flatEdges_19, flatEdges_20, flatEdges_21, flatEdges_22, flatEdges_23, flatEdges_24, flatEdges_25, flatEdges_26, flatEdges_27, flatEdges_28, flatEdges_29, flatEdges_30, flatEdges_31, flatEdges_32, flatEdges_33, flatEdges_34, flatEdges_35, flatEdges_36, flatEdges_37, flatEdges_38, flatEdges_39, flatEdges_40, flatEdges_41, flatEdges_42, flatEdges_43, flatEdges_44, flatEdges_45, flatEdges_46, flatEdges_47, flatEdges_48, flatEdges_49, flatEdges_50, flatEdges_51, flatEdges_52, flatEdges_53, flatEdges_54, flatEdges_55, flatEdges_56, flatEdges_57, flatEdges_58, flatEdges_59, flatEdges_60, flatEdges_61, flatEdges_62, flatEdges_63, flatEdges_64, flatEdges_65, flatEdges_66, flatEdges_67, flatEdges_68, flatEdges_69, flatEdges_70, flatEdges_71, flatEdges_72, flatEdges_73, flatEdges_74, flatEdges_75, flatEdges_76, flatEdges_77, flatEdges_78, flatEdges_79, flatEdges_80, flatEdges_81, flatEdges_82, flatEdges_83, flatEdges_84, flatEdges_85, flatEdges_86, flatEdges_87, flatEdges_88, flatEdges_89, flatEdges_90, flatEdges_91, flatEdges_92, flatEdges_93, flatEdges_94, flatEdges_95, flatEdges_96, flatEdges_97, flatEdges_98, flatEdges_99, flatEdges_100, flatEdges_101, flatEdges_102, flatEdges_103, flatEdges_104, flatEdges_105, flatEdges_106, flatEdges_107, flatEdges_108, flatEdges_109, flatEdges_110, flatEdges_111, flatEdges_112, flatEdges_113, flatEdges_114, flatEdges_115, flatEdges_116, flatEdges_117, flatEdges_118, flatEdges_119, flatEdges_120, flatEdges_121, flatEdges_122, flatEdges_123, flatEdges_124, flatEdges_125, flatEdges_126, flatEdges_127, flatEdges_128, flatEdges_129, flatEdges_130, flatEdges_131, flatEdges_132, flatEdges_133, flatEdges_134, flatEdges_135, flatEdges_136, flatEdges_137, flatEdges_138, flatEdges_139, flatEdges_140, flatEdges_141, flatEdges_142, flatEdges_143, flatEdges_144, flatEdges_145, flatEdges_146, flatEdges_147, flatEdges_148, flatEdges_149, flatEdges_150, flatEdges_151, flatEdges_152, flatEdges_153, flatEdges_154, flatEdges_155, flatEdges_156, flatEdges_157, flatEdges_158, flatEdges_159, flatEdges_160, flatEdges_161, flatEdges_162]
private def leafHints_0 : Array Nat := #[0, 1, 1, 1, 2, 1, 5, 2, 1, 2, 1, 1, 2, 1, 1, 17, 1, 2, 1, 7, 1, 1, 1, 1, 3, 1, 1, 17, 1, 1, 1, 2, 4, 1, 1, 8, 2, 4, 1, 3, 3, 1, 1, 3, 1, 17, 1, 1, 1, 2, 2, 1, 1, 1, 2, 8, 1, 2, 1, 6, 2, 1, 2, 1, 1, 1, 1, 2, 4, 1, 2, 2, 1, 1, 1, 1, 4, 9, 1, 1, 2, 1, 3, 1, 1, 3, 1, 1, 17, 1, 1, 1, 1, 2, 1, 3, 1, 2, 2, 2, 3, 2, 1, 1, 1, 2, 3, 17, 1, 1, 1, 1, 1, 1, 1, 3, 7, 4, 10, 11, 2, 1, 1, 17, 5, 1, 8, 1]
private def leafHints_1 : Array Nat := #[4, 1, 2, 1, 1, 17, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 3, 2, 3, 2, 1, 1, 3, 2, 9, 2, 2, 1, 1, 17, 2, 5, 1, 10, 2, 11, 6, 17, 3, 3, 2, 1, 10, 17, 2, 2, 4, 1, 17, 2, 5, 3, 2, 4, 7, 5, 3, 2, 3, 9, 15, 3, 2, 2, 1, 2, 2, 5, 2, 2, 3, 7, 4, 1, 2, 4, 6, 12, 2, 7, 2, 16, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 1, 17, 1, 2, 2, 1, 17, 2, 1, 1, 14, 2, 2, 2]
private def leafHints_2 : Array Nat := #[3, 6, 2, 3, 3, 1, 17, 2, 4, 3, 6, 1, 3, 2, 2, 2, 1, 5, 2, 3, 3, 3, 7, 1, 2, 2, 13, 2, 2, 1, 17, 3, 1, 11, 2, 4, 2, 2, 1, 1, 3, 2, 17, 5, 3, 3, 7, 1, 2, 2, 2, 3, 4, 7, 2, 4, 4, 1, 1, 2, 2, 1, 2, 1, 1, 1, 4, 2, 1, 2, 2, 1, 1, 4, 1, 17, 1, 1, 5, 1, 2, 2, 3, 1, 2, 1, 3, 1, 2, 2, 14, 2, 3, 3, 2, 2, 16, 3, 4, 3, 16, 1, 1, 17, 1, 3, 1, 15, 17, 3, 3, 3, 5, 17, 3, 1, 3, 6, 1, 2, 2, 3, 4, 2, 4, 8, 11, 1]
private def leafHints_3 : Array Nat := #[1, 1, 4, 4, 12, 1, 3, 2, 3, 3, 5, 1, 3, 10, 1, 1, 2, 2, 17, 3, 2, 3, 8, 2, 3, 1, 1, 1, 6, 2, 3, 1, 1, 9, 1, 17, 1, 4, 1, 3, 5, 1, 1, 17, 1, 1, 5, 3, 1, 4, 17, 1, 2, 2, 6, 1, 2, 3, 2, 3, 1, 2, 4, 2, 6, 1, 8, 4, 1, 2, 2, 1, 3, 1, 8, 1, 17, 2, 1, 1, 5, 1, 4, 5, 1, 2, 2, 2, 2, 2, 2, 2, 14, 14, 2, 2, 2, 5, 1, 6, 2, 2, 3, 4, 2, 2, 17, 1, 6, 2, 3, 5, 2, 3, 5, 1, 5, 13, 17, 7, 17, 17, 3, 9, 3, 3, 17, 2]
private def leafHints_4 : Array Nat := #[2, 2, 2, 2, 5, 1, 1, 2, 2, 4, 1, 1, 5, 2, 2, 2, 2, 1, 2, 2, 2, 1, 3, 2, 4, 2, 17, 1, 1, 1, 2, 17, 1, 2, 2, 1, 1, 3, 4, 6, 1, 1, 2, 2, 2, 2, 5, 2, 2, 2, 7, 9, 6, 17, 2, 5, 5, 2, 5, 6, 5, 4, 1, 17, 3, 5, 1, 16, 2, 3, 10, 17, 3, 9, 17, 17, 2, 2, 1, 1, 6, 2, 2, 2, 1, 1, 2, 5, 17, 8, 5, 12, 2, 2, 1, 4, 4, 1, 1, 17, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 1, 1, 1, 2, 4, 1, 1, 5, 2, 2, 1, 1, 1]
private def leafHints_5 : Array Nat := #[1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 6, 7, 2, 2, 2, 2, 16, 17, 3, 1, 7, 2, 2, 2, 15, 15, 1, 3, 4, 2, 8, 10, 2, 3, 8, 11, 3, 1, 1, 1, 3, 9, 1, 13, 1, 1, 1, 1, 1, 3, 3, 2, 2, 4, 5, 9, 11, 1, 3, 3, 1, 1, 4, 8, 1, 2, 14, 2, 17, 1, 3, 5, 1, 1, 2, 12, 1, 1, 3, 4, 17, 2, 2, 2, 2, 3, 2, 4, 10, 14, 1, 2, 2, 5, 6, 2, 4, 4, 6, 1, 9, 9, 7, 9, 1, 10, 2, 1, 1, 4, 2, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 3, 16, 3, 7, 17, 1, 2]
private def leafHints_6 : Array Nat := #[4, 5, 3, 4, 6, 15, 17, 3, 5, 14, 17, 1, 2, 2, 8, 3, 17, 17, 4, 4, 3, 3, 2, 2, 3, 3, 1, 17, 1, 4, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 3, 6, 5, 2, 13, 17, 17, 5, 2, 2, 10, 2, 2, 2, 3, 2, 2, 10, 17, 17, 2, 2, 12, 17, 17, 9, 4, 17, 17, 3, 17, 6, 2, 3, 5, 2, 3, 6, 4, 2, 5, 2, 6, 14, 17, 17, 2, 2, 2, 2, 9, 10, 3, 7, 15, 17, 2, 17, 5, 2, 2, 3, 6, 2, 2, 3, 6, 5, 10, 3, 3, 3, 6, 2, 17, 17, 17, 2, 2, 2, 1, 2, 2, 17, 4]
private def leafHints_7 : Array Nat := #[2, 11, 4, 7, 5, 4, 2, 3, 5, 2, 5, 6, 5, 10, 4, 5, 7, 17, 4, 8, 6, 2, 2, 2, 6, 4, 2, 11, 4, 8, 11, 17, 17, 17, 2, 2, 3, 7, 8, 2, 6, 12, 4, 17, 5, 2, 3, 3, 5, 3, 5, 6, 12, 17, 4, 4, 5, 2, 2, 2, 17, 2, 2, 3, 5, 4, 9, 2, 3, 1, 4, 2, 3, 8, 2, 2, 9, 4, 10, 5, 4, 3, 4, 7, 10, 3, 4, 4, 10, 12, 17, 4, 4, 7, 4, 4, 7, 2, 4, 4, 6, 4, 6, 2, 2, 13, 4, 5, 8, 11, 17, 17, 1, 1, 17, 2, 3, 7, 1, 8, 2, 4, 4, 8, 11, 17, 17, 17]
private def leafHints_8 : Array Nat := #[8, 11, 14, 4, 8, 2, 3, 2, 17, 3, 4, 8, 5, 2, 2, 17, 11, 17, 3, 2, 3, 2, 17, 4, 10, 6, 11, 1, 3, 3, 3, 2, 4, 12, 2, 4, 3, 4, 11, 2, 3, 2, 3, 11, 2, 4, 1, 2, 2, 2, 3, 7, 3, 2, 1, 1, 2, 4, 1, 2, 3, 5, 10, 9, 11, 2, 10, 17, 2, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 2, 2, 2, 5, 13, 3, 4, 6, 7, 2, 15, 2, 4, 2, 8, 17, 3, 2, 2, 8, 1, 3, 17, 17, 3, 3, 3, 10, 3, 3, 8, 1, 3, 13, 4, 2, 1, 2, 17, 3, 3, 5, 3, 3, 4, 3, 8]
private def leafHints_9 : Array Nat := #[16, 3, 3, 8, 13, 5, 4, 8, 14, 4, 5, 4, 8, 12, 2, 5, 9, 15, 7, 15, 7, 15, 4, 8, 17, 17, 3, 4, 6, 12, 4, 6, 2, 2, 3, 3, 1, 1, 1, 2, 7, 11, 17, 3, 4, 2, 3, 2, 3, 4, 6, 4, 6, 4, 9, 7, 9, 17, 2, 3, 2, 8, 2, 2, 1, 4, 2, 2, 2, 2, 3, 2, 3, 17, 2, 2, 2, 7, 17, 10, 2, 6, 2, 3, 2, 12, 7, 1, 8, 7, 2, 1, 17, 3, 3, 8, 17, 4, 2, 6, 1, 3, 9, 1, 17, 3, 2, 8, 5, 3, 2, 17, 17, 3, 5, 3, 6, 3, 3, 3, 6, 15, 4, 9, 3, 3, 3, 9]
private def leafHints_10 : Array Nat := #[1, 1, 17, 1, 2, 1, 1, 17, 7, 5, 11, 3, 12, 10, 17, 17, 3, 17, 6, 1, 2, 3, 5, 5, 17, 2, 3, 6, 14, 3, 3, 2, 2, 3, 9, 17, 3, 17, 10, 5, 17, 5, 9, 3, 1, 1, 1, 1, 1, 6, 1, 4, 1, 2, 6, 2, 1, 1, 1, 4, 3, 10, 4, 11, 1, 1, 2, 1, 5, 1, 1, 1, 3, 4, 11, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4, 10, 17, 7, 2, 3, 4, 3, 4, 3, 9, 17, 2, 3, 17, 3, 17, 3, 2, 4, 17, 2, 2, 4, 5, 8, 15, 5, 5, 5, 5, 1, 2, 6, 8, 2, 3, 2, 3, 17, 5, 5, 2, 4]
private def leafHints_11 : Array Nat := #[3, 3, 4, 5, 10, 2, 2, 2, 9, 12, 1, 2, 9, 2, 1, 17, 1, 3, 1, 1, 17, 2, 3, 3, 1, 2, 4, 1, 3, 3, 17, 2, 3, 5, 14, 2, 2, 17, 1, 1, 2, 2, 1, 1, 1, 11, 14, 3, 4, 5, 1, 1, 1, 1, 2, 2, 2, 2, 5, 1, 2, 2, 1, 5, 11, 4, 4, 14, 17, 2, 4, 17, 1, 2, 1, 3, 8, 17, 2, 3, 2, 2, 2, 1, 17, 17, 17, 2, 2, 17, 3, 7, 10, 1, 1, 11, 3, 4, 5, 2, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 2, 2, 2, 2, 2, 6, 8, 2, 11, 2, 3, 4, 4, 2, 8, 4, 1, 1]
private def leafHints_12 : Array Nat := #[1, 2, 2, 2, 2, 1, 3, 14, 1, 3, 3, 5, 3, 1, 3, 14, 2, 17, 3, 2, 3, 4, 5, 7, 4, 4, 2, 8, 8, 2, 3, 2, 7, 16, 17, 5, 5, 7, 2, 1, 3, 4, 6, 1, 17, 2, 2, 5, 8, 3, 3, 4, 6, 15, 3, 17, 4, 14, 17, 1, 7, 9, 17, 2, 10, 3, 7, 2, 1, 17, 2, 5, 1, 1, 3, 17, 1, 3, 1, 5, 1, 1, 1, 2, 4, 17, 7, 9, 9, 1, 5, 9, 1, 3, 3, 1, 2, 3, 1, 1, 1, 1, 1, 1, 2, 3, 2, 6, 1, 4, 17, 1, 17, 2, 4, 3, 3, 9, 17, 1, 2, 2, 5, 13, 16, 17, 7, 8]
private def leafHints_13 : Array Nat := #[8, 2, 2, 13, 16, 17, 7, 8, 8, 3, 3, 3, 3, 3, 3, 2, 2, 13, 15, 16, 2, 2, 3, 7, 15, 17, 10, 10, 7, 7, 10, 13, 14, 15, 16, 5, 11, 12, 12, 3, 9, 12, 12, 2, 2, 2, 2, 2, 2, 2, 6, 15, 17, 17, 17, 9, 17, 3, 3, 2, 2, 2, 3, 9, 13, 17, 17, 2, 6, 17, 2, 1, 1, 17, 7, 8, 2, 2, 2, 12, 5, 5, 11, 12, 12, 1, 1, 1, 3, 3, 1, 2, 8, 1, 1, 10, 2, 3, 6, 8, 4, 8, 3, 2, 1, 7, 7, 2, 15, 17, 17, 17, 1, 1, 1, 2, 5, 5, 3, 3, 17, 1, 1, 1, 1, 1, 3, 5]
private def leafHints_14 : Array Nat := #[5, 1, 2, 13, 1, 1, 17, 3, 3, 5, 5, 5, 4, 2, 4, 8, 12, 13, 3, 3, 3, 3, 2, 3, 3, 4, 10, 13, 16, 2, 6, 8, 16, 17, 17, 5, 4, 4, 4, 9, 17, 8, 16, 17, 2, 3, 3, 7, 14, 3, 2, 17, 2, 7, 17, 5, 5, 17, 2, 2, 2, 2, 2, 6, 7, 7, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 8, 12, 12, 6, 6, 2, 2, 2, 1, 2, 3, 3, 2, 5, 7, 2, 2, 2, 2, 3, 3, 4, 12, 15, 15, 2, 2, 4, 2, 8, 17, 17, 6, 17, 2, 2, 2, 2, 17, 7, 10, 13, 2, 2]
private def leafHints_15 : Array Nat := #[2, 2, 2, 4, 8, 3, 17, 17, 5, 10, 11, 2, 2, 2, 5, 5, 2, 2, 4, 4, 9, 2, 12, 2, 3, 4, 6, 7, 7, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 6, 1, 8, 2, 1, 5, 8, 12, 1, 16, 17, 2, 2, 4, 4, 4, 2, 2, 3, 3, 3, 4, 4, 6, 7, 7, 2, 2, 2, 2, 2, 2, 16, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 6, 12, 7, 15, 17, 17, 3, 17, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 3, 3, 4, 5, 9, 11, 1, 1, 2, 13, 2, 2, 2, 3, 6, 7, 1, 4, 8, 14, 17, 17, 17, 1, 17, 5, 5, 3]
private def leafHints_16 : Array Nat := #[4, 4, 7, 7, 13, 17, 17, 2, 2, 2, 3, 17, 8, 16, 17, 17, 3, 5, 17, 2, 2, 3, 9, 10, 2, 3, 5, 5, 16, 3, 3, 2, 2, 9, 12, 12, 5, 10, 11, 11, 2, 2, 3, 5, 5, 3, 3, 4, 4, 3, 8, 9, 1, 1, 1, 10, 7, 8, 8, 2, 2, 3, 3, 2, 2, 3, 4, 4, 2, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 9, 14, 14, 4, 3, 5, 5, 1, 2, 2, 2, 2, 2, 7, 8, 8, 2, 3, 8, 16, 8, 17, 17, 8, 17, 2, 4, 6, 8, 2, 17, 1, 17, 6, 7, 9, 8, 12, 13, 6, 7, 8, 3, 9, 11, 12, 4, 5, 11]
private def leafHints_17 : Array Nat := #[13, 2, 4, 6, 6, 6, 17, 4, 5, 5, 5, 5, 6, 4, 5, 5, 5, 5, 6, 7, 8, 3, 5, 4, 8, 10, 3, 4, 4, 8, 9, 3, 6, 4, 8, 3, 6, 7, 15, 17, 17, 1, 1, 5, 5, 3, 3, 17, 7, 9, 7, 8, 2, 2, 3, 3, 3, 2, 2, 5, 4, 8, 2, 16, 3, 3, 5, 5, 6, 12, 17, 4, 4, 2, 3, 3, 4, 2, 3, 3, 3, 4, 8, 12, 2, 4, 6, 4, 7, 16, 17, 17, 17, 4, 4, 9, 2, 4, 6, 2, 4, 6, 3, 5, 4, 4, 17, 17, 17, 17, 5, 2, 8, 2, 4, 9, 12, 17, 17, 17, 3, 3, 4, 4, 3, 3, 3, 2]
private def leafHints_18 : Array Nat := #[7, 3, 5, 3, 3, 9, 3, 2, 11, 4, 4, 8, 15, 17, 17, 6, 17, 2, 17, 17, 17, 4, 6, 3, 3, 4, 4, 8, 15, 17, 17, 17, 4, 6, 5, 2, 2, 6, 17, 3, 3, 5, 6, 3, 5, 3, 4, 8, 15, 17, 17, 17, 3, 3, 4, 4, 3, 4, 8, 15, 17, 17, 17, 4, 4, 6, 7, 8, 15, 17, 17, 17, 4, 4, 5, 5, 5, 5, 5, 5, 4, 4, 4, 10, 11, 9, 15, 17, 17, 2, 6, 7, 2, 17, 4, 4, 9, 11, 2, 2, 8, 2, 3, 3, 13, 6, 3, 3, 3, 9, 3, 3, 3, 4, 2, 2, 2, 3, 6, 3, 4, 4, 8, 17, 17, 17, 4, 5]
private def leafHints_19 : Array Nat := #[17, 4, 5, 6, 5, 2, 2, 6, 8, 17, 2, 2, 7, 2, 3, 3, 12, 7, 4, 4, 4, 6, 5, 2, 2, 6, 6, 17, 8, 15, 8, 17, 17, 1, 5, 9, 2, 17, 9, 2, 3, 3, 11, 17, 17, 2, 17, 2, 2, 4, 17, 2, 2, 2, 2, 3, 6, 4, 4, 5, 5, 2, 2, 2, 2, 9, 2, 2, 6, 2, 2, 2, 2, 9, 4, 4, 5, 5, 6, 6, 2, 3, 3, 3, 9, 6, 4, 5, 5, 5, 6, 8, 4, 7, 10, 8, 17, 17, 3, 4, 9, 3, 4, 6, 3, 3, 5, 2, 2, 3, 7, 3, 3, 1, 3, 14, 8, 16, 9, 17, 3, 3, 7, 6, 2, 7, 6, 3]
private def leafHints_20 : Array Nat := #[2, 2, 7, 5, 9, 3, 3, 2, 3, 2, 2, 2, 3, 13, 1, 2, 2, 2, 9, 17, 17, 3, 3, 3, 3, 3, 5, 9, 3, 7, 3, 2, 12, 3, 2, 5, 9, 17, 2, 2, 3, 3, 2, 3, 4, 11, 2, 3, 2, 4, 6, 4, 2, 3, 8, 15, 17, 17, 4, 5, 4, 13, 5, 11, 17, 2, 11, 3, 3, 6, 8, 17, 17, 17, 3, 3, 4, 3, 6, 3, 4, 2, 2, 3, 8, 17, 17, 17, 3, 3, 4, 2, 2, 3, 2, 2, 3, 4, 4, 2, 2, 3, 4, 5, 6, 2, 2, 3, 4, 4, 5, 14, 4, 3, 17, 17, 2, 17, 17, 2, 2, 2, 3, 2, 2, 2, 3, 2]
private def leafHints_21 : Array Nat := #[3, 3, 4, 3, 2, 2, 2, 3, 2, 2, 2, 3, 11, 17, 17, 17, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 4, 2, 11, 17, 17, 17, 2, 2, 3, 4, 4, 4, 5, 6, 3, 3, 5, 11, 17, 17, 17, 4, 4, 4, 5, 6, 11, 17, 17, 17, 6, 6, 6, 9, 3, 8, 17, 5, 9, 3, 4, 4, 3, 2, 5, 2, 17, 11, 17, 17, 3, 4, 4, 5, 2, 2, 4, 5, 2, 3, 6, 6, 6, 6, 2, 8, 3, 2, 6, 5, 5, 3, 17, 2, 2, 1, 6, 17, 2, 2, 3, 5, 2, 11, 2, 11, 2, 4, 17, 9, 15, 17, 2, 2, 14, 17, 4, 9, 15, 1, 2]
private def leafHints_22 : Array Nat := #[2, 1, 2, 12, 4, 4, 17, 1, 1, 17, 2, 2, 2, 2, 9, 15, 17, 17, 13, 17, 17, 2, 8, 16, 17, 17, 2, 8, 16, 17, 17, 2, 2, 2, 8, 16, 17, 17, 2, 2, 2, 3, 7, 15, 17, 17, 3, 14, 17, 17, 3, 13, 17, 17, 3, 17, 17, 17, 17, 2, 3, 2, 8, 13, 17, 17, 2, 4, 4, 15, 4, 6, 6, 17, 17, 4, 4, 1, 3, 3, 3, 3, 2, 1, 1, 1, 1, 6, 1, 7, 1, 4, 4, 4, 4, 2, 1, 8, 17, 17, 2, 9, 3, 3, 3, 3, 3, 3, 3, 4, 4, 8, 17, 4, 3, 4, 8, 17, 3, 4, 4, 3, 5, 8, 15, 17, 6, 3]
private def leafHints_23 : Array Nat := #[3, 8, 13, 17, 7, 15, 17, 3, 13, 17, 13, 17, 3, 3, 17, 17, 17, 10, 17, 17, 2, 8, 15, 17, 2, 3, 2, 8, 9, 2, 10, 13, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 8, 8, 14, 2, 7, 17, 14, 3, 3, 12, 17, 17, 2, 1, 2, 7, 1, 10, 16, 2, 6, 10, 14, 1, 17, 2, 4, 1, 1, 17, 3, 8, 5, 3, 1, 5, 17, 2, 2, 2, 9, 15, 17, 17, 17, 1, 3, 3, 2, 2, 1, 2, 14, 17, 17, 17, 2, 9, 11, 17, 2, 4, 17, 3, 1, 5, 11, 1, 2, 1, 3, 3, 7, 2, 3, 3, 3, 3, 4, 3, 3, 3, 2, 3, 2, 3]
private def leafHints_24 : Array Nat := #[4, 4, 2, 6, 15, 1, 3, 3, 3, 6, 2, 10, 3, 6, 13, 17, 3, 2, 2, 16, 4, 17, 17, 1, 17, 7, 3, 3, 9, 17, 5, 1, 2, 2, 4, 17, 17, 3, 1, 3, 2, 2, 2, 2, 2, 1, 5, 5, 2, 12, 1, 1, 14, 1, 1, 1, 1, 1, 6, 6, 10, 1, 2, 15, 2, 4, 4, 6, 2, 2, 3, 3, 2, 2, 2, 2, 3, 3, 1, 4, 4, 2, 2, 2, 2, 3, 4, 4, 5, 8, 2, 2, 2, 2, 5, 1, 11, 1, 2, 3, 3, 6, 3, 3, 3, 4, 1, 2, 3, 3, 3, 2, 13, 3, 3, 3, 3, 4, 5, 2, 2, 13, 17, 3, 2, 2, 4, 3]
private def leafHints_25 : Array Nat := #[2, 11, 2, 4, 17, 3, 5, 17, 1, 2, 2, 2, 17, 2, 3, 3, 7, 4, 4, 3, 4, 3, 9, 1, 16, 17, 17, 1, 1, 1, 2, 2, 2, 8, 9, 3, 3, 17, 4, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 8, 14, 17, 17, 17, 17, 3, 3, 3, 17, 4, 4, 4, 4, 4, 4, 4, 4, 17, 17, 17, 2, 4, 17, 2, 2, 17, 2, 2, 2, 2, 17, 2, 4, 5, 4, 4, 2, 14, 17, 17, 17, 3, 3, 17, 17, 2, 2, 2, 3, 5, 2, 4, 7, 14, 17, 17, 17, 17, 2, 17]
private def leafHints_26 : Array Nat := #[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 3, 3, 3, 2, 4, 4, 4, 2, 4, 3, 5, 7, 14, 17, 17, 17, 17, 2, 17, 3, 3, 3, 4, 4, 6, 6, 2, 2, 2, 2, 2, 4, 7, 14, 17, 17, 17, 17, 2, 2, 2, 17, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 14, 17, 17, 17, 17, 2, 2, 17, 4, 4, 7, 12, 17, 17, 4, 17, 2, 2, 17, 2, 4, 4, 4, 4, 5, 8, 4, 13, 17, 17, 17, 3, 17, 8, 4, 4, 4, 4, 6, 6, 4, 7, 12, 17, 17, 17, 2, 2, 17, 2, 2, 2, 13, 17, 17, 17, 2, 17, 4, 7, 13, 17]
private def leafHints_27 : Array Nat := #[17, 17, 7, 13, 17, 17, 17, 7, 13, 17, 17, 17, 4, 5, 7, 13, 17, 17, 17, 3, 4, 5, 7, 12, 17, 17, 17, 4, 4, 13, 17, 17, 12, 17, 17, 4, 4, 4, 4, 13, 17, 17, 7, 13, 17, 17, 4, 7, 12, 17, 17, 13, 17, 17, 7, 13, 17, 7, 13, 17, 13, 17, 7, 13, 16, 16, 17, 7, 15, 7, 13, 12, 7, 11, 7, 10, 8, 7, 6, 5, 17, 17, 17, 17, 3, 17, 17, 17, 3, 3, 3, 2, 2, 2, 1, 2, 17, 17, 3, 17, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 17, 17, 17, 2, 17, 17, 11, 16, 17, 17, 17, 17]
def leafHints : Array (Array Nat) := #[leafHints_0, leafHints_1, leafHints_2, leafHints_3, leafHints_4, leafHints_5, leafHints_6, leafHints_7, leafHints_8, leafHints_9, leafHints_10, leafHints_11, leafHints_12, leafHints_13, leafHints_14, leafHints_15, leafHints_16, leafHints_17, leafHints_18, leafHints_19, leafHints_20, leafHints_21, leafHints_22, leafHints_23, leafHints_24, leafHints_25, leafHints_26, leafHints_27]
def frontierRoots : Array Nat := #[0, 0, 15, 88, 460, 1654, 3237, 3572, 3578, 1655]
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


/- Merge this body after the direct flat-trie data. -/

def packedAt (blocks : Array (Array Nat)) (i : Nat) : Nat :=
  let block := (blocks[i / 128]?).getD #[]
  (block[i % 128]?).getD 0

def nodeStart (i : Nat) : Nat := packedAt nodeHeaders i / 2

def nodeStop (i : Nat) : Nat := nodeStart (i + 1)

def nodeTerminal (i : Nat) : Bool := packedAt nodeHeaders i % 2 == 1

def edgeAt (i : Nat) : Nat × Nat :=
  let code := packedAt flatEdges i
  (packedAt dictionary (code / 8192), code % 8192)

def nodeEdges (i : Nat) : List (Nat × Nat) :=
  (List.range (nodeStop i - nodeStart i)).map (fun a => edgeAt (nodeStart i + a))

def edgeSearch (wire : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let edge := edgeAt mid
      if edge.1 < wire then edgeSearch wire fuel (mid + 1) hi
      else if wire < edge.1 then edgeSearch wire fuel lo mid
      else some edge.2
    else none

private lemma edgeAt_mem {i a : Nat} (hl : nodeStart i ≤ a) (hh : a < nodeStop i) :
    edgeAt a ∈ nodeEdges i := by
  unfold nodeEdges
  apply List.mem_map.2
  refine ⟨a - nodeStart i, List.mem_range.2 (by omega), ?_⟩
  have he : nodeStart i + (a - nodeStart i) = a := by omega
  rw [he]

private lemma edgeSearch_sound (wire fuel : Nat) :
    ∀ lo hi i j,
      nodeStart i ≤ lo → hi ≤ nodeStop i →
      edgeSearch wire fuel lo hi = some j → (wire, j) ∈ nodeEdges i := by
  induction fuel with
  | zero =>
    intro lo hi i j _ _ h
    simp [edgeSearch] at h
  | succ fuel ih =>
    intro lo hi i j hstart hstop h
    by_cases hlt : lo < hi
    · let mid := (lo + hi) / 2
      have hmidlo : lo ≤ mid := by dsimp [mid]; omega
      have hmidhi : mid < hi := by dsimp [mid]; omega
      by_cases hright : (edgeAt mid).1 < wire
      · apply ih (mid + 1) hi i j (by omega) hstop
        simpa [edgeSearch, hlt, mid, hright] using h
      · by_cases hleft : wire < (edgeAt mid).1
        · apply ih lo mid i j hstart (by omega)
          simpa [edgeSearch, hlt, mid, hright, hleft] using h
        · have hwire : (edgeAt mid).1 = wire := by omega
          have hchild : (edgeAt mid).2 = j := by
            simpa [edgeSearch, hlt, mid, hright, hleft] using h
          have pair : edgeAt mid = (wire, j) := Prod.ext hwire hchild
          exact pair ▸ edgeAt_mem (by omega : nodeStart i ≤ mid)
            (by omega : mid < nodeStop i)
    · simp [edgeSearch, hlt] at h

def trieAccepts : List Nat → Nat → Bool
  | [], i => nodeTerminal i
  | wire :: ws, i =>
    match edgeSearch wire 16 (nodeStart i) (nodeStop i) with
    | none => false
    | some j => trieAccepts ws j

def trieEnumerate : Nat → Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, i =>
    (if nodeTerminal i then [[]] else []) ++
      (nodeEdges i).flatMap (fun (wire, j) => (trieEnumerate fuel j).map (List.cons wire))

private lemma trieAccepts_mem (ws : List Nat) :
    ∀ i fuel, ws.length < fuel →
      trieAccepts ws i = true → ws ∈ trieEnumerate fuel i := by
  induction ws with
  | nil =>
    intro i fuel hf h
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have ht : nodeTerminal i = true := h
      simp [trieEnumerate, ht]
  | cons wire ws ih =>
    intro i fuel hf h
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      cases hfind : edgeSearch wire 16 (nodeStart i) (nodeStop i) with
      | none => simp [trieAccepts, hfind] at h
      | some j =>
        have htail : trieAccepts ws j = true := by
          simpa [trieAccepts, hfind] using h
        have hl : ws.length < fuel := by simpa using hf
        have hmem := ih j fuel hl htail
        have hedge : (wire, j) ∈ nodeEdges i :=
          edgeSearch_sound wire 16 _ _ i j (Nat.le_refl _) (Nat.le_refl _) hfind
        apply List.mem_append_right
        exact List.mem_flatMap.2 ⟨(wire, j), hedge, List.mem_map.2 ⟨ws, hmem, rfl⟩⟩

def bucketRoot (s : Nat) : Nat := (frontierRoots[s]?).getD 0

def states (s : Nat) : List (List Nat) := trieEnumerate 12 (bucketRoot s)

def listed (s : Nat) (ws : List Nat) : Bool :=
  decide ((sortState ws).length < 12) && trieAccepts (sortState ws) (bucketRoot s)

lemma listed_mem {s : Nat} {ws : List Nat} (h : listed s ws = true) :
    (sortState ws) ∈ states s := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact trieAccepts_mem _ _ _ h.1 h.2



/- Merge after FlatMembership. The sizes are only hints and need no proof. -/

def trieChunks : Nat → Nat → List Nat → List (List (List Nat))
  | 0, _, _ => []
  | fuel + 1, i, wordsSoFar =>
    if packedAt leafHints i ≤ 16 then
      [(trieEnumerate (fuel + 1) i).map (fun row => wordsSoFar ++ row)]
    else
      (if nodeTerminal i then [[wordsSoFar]] else []) ++
        (nodeEdges i).flatMap (fun (wire, child) => trieChunks fuel child (wordsSoFar ++ [wire]))

private lemma flatten_flatMap_lists {α β : Type} (xs : List α) (f : α → List (List β)) :
    (xs.flatMap f).flatten = xs.flatMap (fun a => (f a).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatten_append, ih]

private lemma trieChunks_flatten (fuel : Nat) : ∀ i wordsSoFar,
    (trieChunks fuel i wordsSoFar).flatten =
      (trieEnumerate fuel i).map (fun row => wordsSoFar ++ row) := by
  induction fuel with
  | zero => intro i wordsSoFar; rfl
  | succ fuel ih =>
    intro i wordsSoFar
    by_cases hs : packedAt leafHints i ≤ 16
    · simp [trieChunks, hs]
    · simp only [trieChunks, hs, if_false, List.flatten_append,
        flatten_flatMap_lists, trieEnumerate, List.map_append, List.map_flatMap]
      have hc :
          (fun e : Nat × Nat =>
            (trieChunks fuel e.2 (wordsSoFar ++ [e.1])).flatten) =
          (fun e : Nat × Nat =>
            ((trieEnumerate fuel e.2).map (List.cons e.1)).map
              (fun row => wordsSoFar ++ row)) := by
        funext e
        rw [ih]
        simp [List.map_map, Function.comp_def, List.append_assoc]
      rw [hc]
      cases ht : nodeTerminal i <;> simp [ht]

def checkedChunks (budget : Nat) : List (List (List Nat)) :=
  trieChunks 12 (bucketRoot budget) []

private lemma checkedChunks_flatten (budget : Nat) :
    (checkedChunks budget).flatten = states budget := by
  simp [checkedChunks, states, trieChunks_flatten]


def blocked (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => ws != [goal]
  | s + 1 => !(nextD truthMask (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(listed s ys)))

private lemma validPairs :
    pairs.all (fun p => truthMask.testBit p.1 && truthMask.testBit p.2 &&
                      !goal.testBit p.1 && goal.testBit p.2) = true := by decide +kernel


def chunkWindow (s lo count : Nat) : Bool :=
  (((checkedChunks s).drop lo).take count).all (fun xs => xs.all (blocked s))

def chunkPass (s i : Nat) : Prop :=
  ∀ xs, (checkedChunks s)[i]? = some xs → xs.all (blocked s) = true

private lemma chunkWindow_sound {s lo count : Nat} (h : chunkWindow s lo count = true) :
    ∀ i, lo ≤ i → i < lo + count → chunkPass s i := by
  intro i hlo hhi xs hi
  have hwin := List.getElem?_take_of_lt
    (l := (checkedChunks s).drop lo) (by omega : i - lo < count)
  rw [List.getElem?_drop, show lo + (i - lo) = i by omega, hi] at hwin
  exact List.all_eq_true.1 h xs (List.mem_of_getElem? hwin)

private lemma blocked_of_chunks {s count : Nat}
    (hs : (checkedChunks s).length = count)
    (hc : ∀ i, 0 ≤ i → i < count → chunkPass s i) :
    (states s).all (blocked s) = true := by
  apply List.all_eq_true.2
  intro ws hw
  rw [← checkedChunks_flatten] at hw
  obtain ⟨xs, hxs, hws⟩ := List.mem_flatten.1 hw
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hxs
  have hsome : (checkedChunks s)[i]? = some xs := List.getElem?_eq_some_iff.2 ⟨hi, he⟩
  have ha := hc i (Nat.zero_le _) (hs ▸ hi) xs hsome
  exact List.all_eq_true.1 ha ws hws

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_0_0 : ∀ i, 0 ≤ i → i < 1 → chunkPass 0 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 0 0 1 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_0 : (states 0).all (blocked 0) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 0).length = 1) (chunkProof_0_0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_1_0 : ∀ i, 0 ≤ i → i < 1 → chunkPass 1 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 1 0 1 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_1 : (states 1).all (blocked 1) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 1).length = 1) (chunkProof_1_0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_2_0 : ∀ i, 0 ≤ i → i < 11 → chunkPass 2 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 2 0 11 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_2 : (states 2).all (blocked 2) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 2).length = 11) (chunkProof_2_0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_3_0 : ∀ i, 0 ≤ i → i < 84 → chunkPass 3 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 3 0 84 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_3 : (states 3).all (blocked 3) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 3).length = 84) (chunkProof_3_0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_0 : ∀ i, 0 ≤ i → i < 178 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 0 178 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_178 : ∀ i, 178 ≤ i → i < 357 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 178 179 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_357 : ∀ i, 357 ≤ i → i < 516 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 357 159 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_516 : ∀ i, 516 ≤ i → i < 674 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 516 158 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_674 : ∀ i, 674 ≤ i → i < 791 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 674 117 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_791 : ∀ i, 791 ≤ i → i < 929 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 791 138 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_4_929 : ∀ i, 929 ≤ i → i < 931 → chunkPass 4 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 4 929 2 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_4 : (states 4).all (blocked 4) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 4).length = 931) (range_split chunkProof_4_0 (range_split chunkProof_4_178 (range_split chunkProof_4_357 (range_split chunkProof_4_516 (range_split chunkProof_4_674 (range_split chunkProof_4_791 (chunkProof_4_929)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_0 : ∀ i, 0 ≤ i → i < 133 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 0 133 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_133 : ∀ i, 133 ≤ i → i < 291 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 133 158 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_291 : ∀ i, 291 ≤ i → i < 409 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 291 118 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_409 : ∀ i, 409 ≤ i → i < 509 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 409 100 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_509 : ∀ i, 509 ≤ i → i < 648 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 509 139 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_648 : ∀ i, 648 ≤ i → i < 832 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 648 184 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_832 : ∀ i, 832 ≤ i → i < 969 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 832 137 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_969 : ∀ i, 969 ≤ i → i < 1188 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 969 219 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1188 : ∀ i, 1188 ≤ i → i < 1370 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1188 182 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1370 : ∀ i, 1370 ≤ i → i < 1523 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1370 153 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1523 : ∀ i, 1523 ≤ i → i < 1663 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1523 140 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1663 : ∀ i, 1663 ≤ i → i < 1812 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1663 149 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1812 : ∀ i, 1812 ≤ i → i < 1944 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1812 132 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_1944 : ∀ i, 1944 ≤ i → i < 2142 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 1944 198 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_2142 : ∀ i, 2142 ≤ i → i < 2316 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 2142 174 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_2316 : ∀ i, 2316 ≤ i → i < 2519 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 2316 203 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_2519 : ∀ i, 2519 ≤ i → i < 2678 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 2519 159 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_2678 : ∀ i, 2678 ≤ i → i < 2851 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 2678 173 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_2851 : ∀ i, 2851 ≤ i → i < 3034 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 2851 183 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3034 : ∀ i, 3034 ≤ i → i < 3250 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3034 216 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3250 : ∀ i, 3250 ≤ i → i < 3479 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3250 229 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3479 : ∀ i, 3479 ≤ i → i < 3697 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3479 218 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3697 : ∀ i, 3697 ≤ i → i < 3834 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3697 137 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3834 : ∀ i, 3834 ≤ i → i < 3961 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3834 127 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_3961 : ∀ i, 3961 ≤ i → i < 4073 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 3961 112 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_4073 : ∀ i, 4073 ≤ i → i < 4209 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 4073 136 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_4209 : ∀ i, 4209 ≤ i → i < 4322 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 4209 113 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_4322 : ∀ i, 4322 ≤ i → i < 4456 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 4322 134 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_4456 : ∀ i, 4456 ≤ i → i < 4571 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 4456 115 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_5_4571 : ∀ i, 4571 ≤ i → i < 4681 → chunkPass 5 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 5 4571 110 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_5 : (states 5).all (blocked 5) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 5).length = 4681) (range_split chunkProof_5_0 (range_split chunkProof_5_133 (range_split chunkProof_5_291 (range_split chunkProof_5_409 (range_split chunkProof_5_509 (range_split chunkProof_5_648 (range_split chunkProof_5_832 (range_split chunkProof_5_969 (range_split chunkProof_5_1188 (range_split chunkProof_5_1370 (range_split chunkProof_5_1523 (range_split chunkProof_5_1663 (range_split chunkProof_5_1812 (range_split chunkProof_5_1944 (range_split chunkProof_5_2142 (range_split chunkProof_5_2316 (range_split chunkProof_5_2519 (range_split chunkProof_5_2678 (range_split chunkProof_5_2851 (range_split chunkProof_5_3034 (range_split chunkProof_5_3250 (range_split chunkProof_5_3479 (range_split chunkProof_5_3697 (range_split chunkProof_5_3834 (range_split chunkProof_5_3961 (range_split chunkProof_5_4073 (range_split chunkProof_5_4209 (range_split chunkProof_5_4322 (range_split chunkProof_5_4456 (chunkProof_5_4571))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_0 : ∀ i, 0 ≤ i → i < 95 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 0 95 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_95 : ∀ i, 95 ≤ i → i < 220 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 95 125 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_220 : ∀ i, 220 ≤ i → i < 324 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 220 104 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_324 : ∀ i, 324 ≤ i → i < 446 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 324 122 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_446 : ∀ i, 446 ≤ i → i < 561 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 446 115 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_561 : ∀ i, 561 ≤ i → i < 659 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 561 98 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_659 : ∀ i, 659 ≤ i → i < 795 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 659 136 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_795 : ∀ i, 795 ≤ i → i < 898 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 795 103 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_898 : ∀ i, 898 ≤ i → i < 1002 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 898 104 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1002 : ∀ i, 1002 ≤ i → i < 1108 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1002 106 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1108 : ∀ i, 1108 ≤ i → i < 1296 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1108 188 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1296 : ∀ i, 1296 ≤ i → i < 1463 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1296 167 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1463 : ∀ i, 1463 ≤ i → i < 1576 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1463 113 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1576 : ∀ i, 1576 ≤ i → i < 1711 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1576 135 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1711 : ∀ i, 1711 ≤ i → i < 1829 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1711 118 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1829 : ∀ i, 1829 ≤ i → i < 1951 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1829 122 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_1951 : ∀ i, 1951 ≤ i → i < 2076 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 1951 125 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2076 : ∀ i, 2076 ≤ i → i < 2200 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2076 124 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2200 : ∀ i, 2200 ≤ i → i < 2317 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2200 117 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2317 : ∀ i, 2317 ≤ i → i < 2439 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2317 122 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2439 : ∀ i, 2439 ≤ i → i < 2625 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2439 186 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2625 : ∀ i, 2625 ≤ i → i < 2790 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2625 165 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2790 : ∀ i, 2790 ≤ i → i < 2982 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2790 192 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_2982 : ∀ i, 2982 ≤ i → i < 3168 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 2982 186 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_3168 : ∀ i, 3168 ≤ i → i < 3391 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 3168 223 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_3391 : ∀ i, 3391 ≤ i → i < 3640 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 3391 249 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_3640 : ∀ i, 3640 ≤ i → i < 3876 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 3640 236 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_3876 : ∀ i, 3876 ≤ i → i < 4003 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 3876 127 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4003 : ∀ i, 4003 ≤ i → i < 4137 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4003 134 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4137 : ∀ i, 4137 ≤ i → i < 4341 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4137 204 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4341 : ∀ i, 4341 ≤ i → i < 4478 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4341 137 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4478 : ∀ i, 4478 ≤ i → i < 4638 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4478 160 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4638 : ∀ i, 4638 ≤ i → i < 4784 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4638 146 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4784 : ∀ i, 4784 ≤ i → i < 4935 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4784 151 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_4935 : ∀ i, 4935 ≤ i → i < 5050 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 4935 115 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_5050 : ∀ i, 5050 ≤ i → i < 5172 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 5050 122 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_5172 : ∀ i, 5172 ≤ i → i < 5291 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 5172 119 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_6_5291 : ∀ i, 5291 ≤ i → i < 5302 → chunkPass 6 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 6 5291 11 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_6 : (states 6).all (blocked 6) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 6).length = 5302) (range_split chunkProof_6_0 (range_split chunkProof_6_95 (range_split chunkProof_6_220 (range_split chunkProof_6_324 (range_split chunkProof_6_446 (range_split chunkProof_6_561 (range_split chunkProof_6_659 (range_split chunkProof_6_795 (range_split chunkProof_6_898 (range_split chunkProof_6_1002 (range_split chunkProof_6_1108 (range_split chunkProof_6_1296 (range_split chunkProof_6_1463 (range_split chunkProof_6_1576 (range_split chunkProof_6_1711 (range_split chunkProof_6_1829 (range_split chunkProof_6_1951 (range_split chunkProof_6_2076 (range_split chunkProof_6_2200 (range_split chunkProof_6_2317 (range_split chunkProof_6_2439 (range_split chunkProof_6_2625 (range_split chunkProof_6_2790 (range_split chunkProof_6_2982 (range_split chunkProof_6_3168 (range_split chunkProof_6_3391 (range_split chunkProof_6_3640 (range_split chunkProof_6_3876 (range_split chunkProof_6_4003 (range_split chunkProof_6_4137 (range_split chunkProof_6_4341 (range_split chunkProof_6_4478 (range_split chunkProof_6_4638 (range_split chunkProof_6_4784 (range_split chunkProof_6_4935 (range_split chunkProof_6_5050 (range_split chunkProof_6_5172 (chunkProof_6_5291))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_0 : ∀ i, 0 ≤ i → i < 125 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 0 125 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_125 : ∀ i, 125 ≤ i → i < 253 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 125 128 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_253 : ∀ i, 253 ≤ i → i < 362 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 253 109 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_362 : ∀ i, 362 ≤ i → i < 490 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 362 128 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_490 : ∀ i, 490 ≤ i → i < 613 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 490 123 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_613 : ∀ i, 613 ≤ i → i < 732 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 613 119 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_732 : ∀ i, 732 ≤ i → i < 862 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 732 130 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_7_862 : ∀ i, 862 ≤ i → i < 940 → chunkPass 7 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 7 862 78 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_7 : (states 7).all (blocked 7) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 7).length = 940) (range_split chunkProof_7_0 (range_split chunkProof_7_125 (range_split chunkProof_7_253 (range_split chunkProof_7_362 (range_split chunkProof_7_490 (range_split chunkProof_7_613 (range_split chunkProof_7_732 (chunkProof_7_862))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_8_0 : ∀ i, 0 ≤ i → i < 26 → chunkPass 8 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 8 0 26 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_8 : (states 8).all (blocked 8) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 8).length = 26) (chunkProof_8_0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma chunkProof_9_0 : ∀ i, 0 ≤ i → i < 1 → chunkPass 9 i :=
  chunkWindow_sound (by decide +kernel : chunkWindow 9 0 1 = true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma checkedBudget_9 : (states 9).all (blocked 9) = true :=
  blocked_of_chunks (by decide +kernel : (checkedChunks 9).length = 1) (chunkProof_9_0)

private lemma checkedStates (s : Nat) (hs : s ≤ 9) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · exact checkedBudget_0
  · exact checkedBudget_1
  · exact checkedBudget_2
  · exact checkedBudget_3
  · exact checkedBudget_4
  · exact checkedBudget_5
  · exact checkedBudget_6
  · exact checkedBudget_7
  · exact checkedBudget_8
  · exact checkedBudget_9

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

private lemma checkedRoots : ∀ i, 0 ≤ i → i < 64 → rootCheckAt i = true :=
  range_split rootBlock_0 (range_split rootBlock_16 (range_split rootBlock_32 (range_split rootBlock_48)))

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

private def rowInput (r : Fin 47) : Fin 6 → Bool :=
  fun i => ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 47,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 47, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 47,
    (18446744043640635392 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744043640635392 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 47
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
      have h21 : truthMask < 2 ^ 47 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744043640635392 : Nat).testBit (tableIndex x)) : False := by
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
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 6]⟩], 17⟩

lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma upper :
    HasCircuitSize 7
      (fun x => (340282366366264861305433618981660393472 : Nat).testBit (tableIndex x))
      11 := by
  exact ⟨witness, witness_legal, by decide, by decide +kernel⟩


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

def fullTarget (x : Fin 7 → Bool) : Bool :=
  (340282366366264861305433618981660393472 : Nat).testBit (tableIndex x)

def cofactor (y : Fin 6 → Bool) : Bool :=
  (18446744043640635392 : Nat).testBit (tableIndex y)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cofactor_one : ∀ y : Fin 6 → Bool, fullTarget (Fin.snoc y true) = cofactor y := by
  decide +kernel

lemma lower_of_cofactor_lower (exclude : ¬ HasCircuitSize 6 cofactor 9)
    (t : Nat) (ht : HasCircuitSize 7 fullTarget t) : 11 ≤ t := by
  by_contra h
  have hdep : ∃ x : Fin 7 → Bool,
      fullTarget (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ fullTarget x := by
    exact ⟨fun _ => true, by decide +kernel⟩
  have hnc : ∃ y y' : Fin 6 → Bool, fullTarget (Fin.snoc y true) ≠ fullTarget (Fin.snoc y' true) := by
    exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨C, hC, hsize, heval⟩ := ht
  have h10 : HasCircuitSize 7 fullTarget (9 + 1) :=
    ⟨C, hC, Nat.le_trans hsize (by omega), heval⟩
  obtain ⟨D, hD, hsizeD, hevalD⟩ := gateFixGate_elim 6 fullTarget true 9 hdep hnc h10
  exact exclude ⟨D, hD, hsizeD, fun y => (hevalD y).trans (cofactor_one y)⟩


lemma excludeCofactor : ¬ HasCircuitSize 6 cofactor 9 := by
  rintro ⟨C, hfan, hsize, hrep⟩
  exact rulesOut C hfan hsize hrep

end PEqualNP.Outside.V_meta_114093__k11_aux

open PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_114093__k11_aux

theorem PEqualNP.Outside.V_meta_114093__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  exact ⟨upper, lower_of_cofactor_lower excludeCofactor⟩
