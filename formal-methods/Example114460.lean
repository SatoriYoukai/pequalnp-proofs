import Init
namespace KW
def truthMask : Nat := 2 ^ 128 - 1

def negD (d w : Nat) : Nat := (w ^^^ truthMask) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : Nat) (ws : List Nat) : Prop :=
  ∀ P : Nat → List Nat → Prop, P 0 [y] →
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

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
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

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega



/-- A pair of opposite-labelled sample rows resolves to one frontier wire. A
    wire's routing region is closed under taking the positive coordinate of
    one pair and the negative coordinate of another. -/
def KWRect {P N : Type} (pick : P → N → Nat) : Prop :=
  ∀ p n q m, pick p n = pick q m → pick p m = pick p n

def KWPositive (d y : Nat) := {i : Nat // d.testBit i = true ∧ y.testBit i = true}
def KWNegative (d y : Nat) := {i : Nat // d.testBit i = true ∧ y.testBit i = false}

structure KWProtocol (d y : Nat) (ws : List Nat) where
  pick : KWPositive d y → KWNegative d y → Nat
  present : ∀ p n, pick p n ∈ ws
  forward : ∀ p n, (pick p n).testBit p.val = true ∧ (pick p n).testBit n.val = false
  rectangle : KWRect pick

def kwExpand {P N : Type} (pick choose : P → N → Nat) (z : Nat)
    (p : P) (n : N) : Nat :=
  if pick p n = z then choose p n else pick p n

theorem kwExpand_rectangle {P N : Type} {pick choose : P → N → Nat} {z a b : Nat}
    (hrect : KWRect pick) (hchoose : KWRect choose)
    (freshA : ∀ p n, pick p n ≠ a) (freshB : ∀ p n, pick p n ≠ b)
    (rangeChoose : ∀ p n, choose p n = a ∨ choose p n = b) :
    KWRect (kwExpand pick choose z) := by
  intro p n q m h
  have old : pick p n = pick q m := by
    by_cases hpn : pick p n = z <;> by_cases hqm : pick q m = z
    · exact hpn.trans hqm.symm
    · simp [kwExpand, hpn, hqm] at h
      rcases rangeChoose p n with ha | hb
      · exact False.elim (freshA q m (h.symm.trans ha))
      · exact False.elim (freshB q m (h.symm.trans hb))
    · simp [kwExpand, hpn, hqm] at h
      rcases rangeChoose q m with ha | hb
      · exact False.elim (freshA p n (h.trans ha))
      · exact False.elim (freshB p n (h.trans hb))
    · simpa [kwExpand, hpn, hqm] using h
  have mixed := hrect p n q m old
  by_cases equalZ : pick p n = z
  · have qZ := old.symm.trans equalZ
    simp [kwExpand, equalZ, qZ] at h
    simpa [kwExpand, mixed, equalZ] using hchoose p n q m h
  · simp [kwExpand, mixed, equalZ]

/-- At AND the negative player reads the left input. At OR the positive
    player reads it. The tie-breaking convention chooses the left input if
    it already has the required bit. -/
def kwChoose {d y : Nat} (conj : Bool) (a b : Nat)
    (p : KWPositive d y) (n : KWNegative d y) : Nat :=
  if conj then (if a.testBit n.val then b else a)
  else (if a.testBit p.val then a else b)

theorem kwChoose_rectangle {d y : Nat} (conj : Bool) (a b : Nat) :
    KWRect (kwChoose (d := d) (y := y) conj a b) := by
  intro p n q m h
  cases conj
  · rfl
  · exact h.symm

theorem kwChoose_range {d y : Nat} (conj : Bool) (a b : Nat)
    (p : KWPositive d y) (n : KWNegative d y) :
    kwChoose conj a b p n = a ∨ kwChoose conj a b p n = b := by
  cases conj <;> simp only [kwChoose, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> simp

theorem kwChoose_forward {d y : Nat} (conj : Bool) (a b : Nat)
    (p : KWPositive d y) (n : KWNegative d y)
    (hp : (if conj then andD d a b else orD d a b).testBit p.val = true)
    (hn : (if conj then andD d a b else orD d a b).testBit n.val = false) :
    (kwChoose conj a b p n).testBit p.val = true ∧
    (kwChoose conj a b p n).testBit n.val = false := by
  have hdp := p.property.1
  have hdn := n.property.1
  cases conj <;> cases hpa : a.testBit p.val <;> cases hna : a.testBit n.val <;>
    simp_all [kwChoose, andD, orD, Nat.testBit_and, Nat.testBit_or]

def kwProtocol_expand {d y a b : Nat} {r : List Nat} (conj : Bool)
    (hnd : (a :: b :: r).Nodup)
    (hz : (if conj then andD d a b else orD d a b) ∉ a :: b :: r)
    (child : KWProtocol d y ((if conj then andD d a b else orD d a b) :: r)) :
    KWProtocol d y (a :: b :: r) := by
  let z := if conj then andD d a b else orD d a b
  let choose := kwChoose (d := d) (y := y) conj a b
  have rangeChoose := kwChoose_range (d := d) (y := y) conj a b
  have ha := (List.nodup_cons.mp hnd).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have faz : z ≠ a := fun h => hz (List.mem_cons.mpr (Or.inl h))
  have fbz : z ≠ b := fun h => hz (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h)))
  have old_mem (p n) : child.pick p n = z ∨ child.pick p n ∈ r :=
    List.mem_cons.mp (child.present p n)
  have freshA (p n) : child.pick p n ≠ a := by
    intro eqA
    rcases old_mem p n with eqZ | memR
    · exact faz (eqZ.symm.trans eqA)
    · exact ha (List.mem_cons_of_mem _ (eqA ▸ memR))
  have freshB (p n) : child.pick p n ≠ b := by
    intro eqB
    rcases old_mem p n with eqZ | memR
    · exact fbz (eqZ.symm.trans eqB)
    · exact hb (eqB ▸ memR)
  refine ⟨kwExpand child.pick choose z, ?_, ?_,
    kwExpand_rectangle child.rectangle (kwChoose_rectangle conj a b) freshA freshB rangeChoose⟩
  · intro p n
    by_cases h : child.pick p n = z
    · rcases rangeChoose p n with hleft | hright
      · simp [kwExpand, h, choose, hleft]
      · simp [kwExpand, h, choose, hright]
    · have hr := (old_mem p n).resolve_left h
      simp [kwExpand, h, hr]
  · intro p n
    have fwd := child.forward p n
    by_cases h : child.pick p n = z
    · rw [h] at fwd
      simpa [kwExpand, h, choose] using kwChoose_forward conj a b p n fwd.1 fwd.2
    · simpa [kwExpand, h] using fwd

/-- Tightness forces each step of a normalized continuation to retire both
    operands. Pull the protocol of its result back through that binary gate. -/
theorem RunD_kwProtocol {d y t : Nat} {ws : List Nat} (run : RunD d y t ws)
    (tight : ws.length = t + 1) (unique : ws.Nodup) : Nonempty (KWProtocol d y ws) := by
  induction run using Run.fold with
  | done =>
    exact ⟨⟨fun _ _ => y, fun _ _ => List.mem_cons_self,
      fun p n => ⟨p.property.2, n.property.2⟩, fun _ _ _ _ _ => rfl⟩⟩
  | perm perm _ ih =>
    obtain ⟨protocol⟩ := ih (perm.length_eq.trans tight) (perm.nodup_iff.mpr unique)
    exact ⟨⟨protocol.pick, fun p n => perm.mem_iff.mp (protocol.present p n),
      protocol.forward, protocol.rectangle⟩⟩
  | one save _ _ _ h _ =>
    have bound := run_len h
    cases save <;> simp [kept] at bound tight <;> omega
  | @two s a b r conj ka kb h0 hd hnew h ih =>
    have bound := run_len h
    cases ka <;> cases kb <;> simp [kept] at bound tight <;> try omega
    have fresh : (if conj then andD d a b else orD d a b) ∉ r :=
      fun hr => hnew (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    obtain ⟨protocol⟩ := ih (by simp [kept]; omega)
      (List.nodup_cons.mpr ⟨fresh, (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2⟩)
    exact ⟨kwProtocol_expand conj unique hnew protocol⟩

/-- Every forward separator on this pair has label w. Existence follows
    from feasibility of a tight continuation, as used in the proof. -/
def KWForced (ws : List Nat) (w p n : Nat) : Prop :=
  ∀ v ∈ ws, v.testBit p = true → v.testBit n = false → v = w

def KWForcedHull (ws : List Nat) (d y w : Nat) (p : KWPositive d y) (n : KWNegative d y) : Prop :=
  (∃ m : KWNegative d y, KWForced ws w p.val m.val) ∧
  (∃ q : KWPositive d y, KWForced ws w q.val n.val)

theorem KWProtocol.forced {d y : Nat} {ws : List Nat} (protocol : KWProtocol d y ws)
    (p : KWPositive d y) (n : KWNegative d y) {w : Nat} (h : KWForced ws w p.val n.val) :
    protocol.pick p n = w :=
  h _ (protocol.present p n) (protocol.forward p n).1 (protocol.forward p n).2

theorem KWProtocol.forcedHull {d y : Nat} {ws : List Nat} (protocol : KWProtocol d y ws)
    (p : KWPositive d y) (n : KWNegative d y) {w : Nat} (h : KWForcedHull ws d y w p n) :
    protocol.pick p n = w := by
  obtain ⟨⟨m, hm⟩, ⟨q, hq⟩⟩ := h
  have left := protocol.forced p m hm
  have right := protocol.forced q n hq
  exact (protocol.rectangle p m q n (left.trans right.symm)).trans left

/-- A certificate consists of two distinct labels and a mixed pair in both
    forced hulls. It rules out all normalized continuations within the budget. -/
theorem noRunD_of_KWConflict {d y budget : Nat} {ws : List Nat}
    (tight : ws.length = budget + 1) (unique : ws.Nodup)
    {w v : Nat} (distinct : w ≠ v) {p : KWPositive d y} {n : KWNegative d y}
    (left : KWForcedHull ws d y w p n) (right : KWForcedHull ws d y v p n) :
    ∀ t ≤ budget, ¬ RunD d y t ws := by
  intro t ht run
  have bound := run_len run
  obtain ⟨protocol⟩ := RunD_kwProtocol run (by omega) unique
  exact distinct ((protocol.forcedHull p n left).symm.trans (protocol.forcedHull p n right))


structure KWConflictWitness where
  pos : Nat
  neg : Nat
  leftWire : Nat
  leftNeg : Nat
  leftPos : Nat
  rightWire : Nat
  rightNeg : Nat
  rightPos : Nat

def kwForcedB (ws : List Nat) (w p n : Nat) : Bool :=
  ws.all fun v => !(v.testBit p && !v.testBit n) || v == w

theorem kwForcedB_sound {ws : List Nat} {w p n : Nat} (h : kwForcedB ws w p n = true) :
    KWForced ws w p n := by
  intro v hv hp hn
  have hrow := List.all_eq_true.mp h v hv
  simpa [hp, hn] using hrow

def KWConflictWitness.valid (c : KWConflictWitness) (d y : Nat) (ws : List Nat) : Bool :=
  c.leftWire != c.rightWire &&
  [c.pos, c.leftPos, c.rightPos].all (fun i => d.testBit i && y.testBit i) &&
  [c.neg, c.leftNeg, c.rightNeg].all (fun i => d.testBit i && !y.testBit i) &&
  kwForcedB ws c.leftWire c.pos c.leftNeg && kwForcedB ws c.leftWire c.leftPos c.neg &&
  kwForcedB ws c.rightWire c.pos c.rightNeg && kwForcedB ws c.rightWire c.rightPos c.neg

theorem KWConflictWitness.excludes {d y budget : Nat} {ws : List Nat} (c : KWConflictWitness)
    (tight : ws.length = budget + 1) (unique : ws.Nodup) (ok : c.valid d y ws = true) :
    ∀ t ≤ budget, ¬ RunD d y t ws := by
  simp only [valid, Bool.and_eq_true, bne_iff_ne, List.all_cons, List.all_nil,
    Bool.not_eq_true', and_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨distinct, hp, hlp, hrp⟩, hn, hln, hrn⟩, hl1⟩, hl2⟩, hr1⟩, hr2⟩ := ok
  apply noRunD_of_KWConflict (p := ⟨c.pos, hp⟩) (n := ⟨c.neg, hn⟩) tight unique distinct
  · exact ⟨⟨⟨c.leftNeg, hln⟩, kwForcedB_sound hl1⟩,
      ⟨⟨c.leftPos, hlp⟩, kwForcedB_sound hl2⟩⟩
  · exact ⟨⟨⟨c.rightNeg, hrn⟩, kwForcedB_sound hr1⟩,
      ⟨⟨c.rightPos, hrp⟩, kwForcedB_sound hr2⟩⟩

def kwReject (d y budget : Nat) (ws : List Nat) (witnesses : List KWConflictWitness) : Bool :=
  ws.length == budget + 1 && decide ws.Nodup && witnesses.any (fun c => c.valid d y ws)

theorem kwReject_sound {d y budget : Nat} {ws : List Nat} {witnesses : List KWConflictWitness}
    (h : kwReject d y budget ws witnesses = true) : ∀ t ≤ budget, ¬ RunD d y t ws := by
  simp only [kwReject, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨tight, unique⟩, c, _, hc⟩ := h
  exact c.excludes tight unique hc


def root114460 : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def table114460 : Nat := 317524098861467636643773995320529168896
def claim114460 : KWConflictWitness := ⟨21, 42, 320265757102059730318470218759311257840, 115, 46, 226854911280625642308916404954512140970, 124, 43⟩

theorem check114460 : kwReject truthMask table114460 6 root114460 [claim114460] = true :=
  by decide +kernel

theorem root114460_lower : ∀ t ≤ 6, ¬ RunD truthMask table114460 t root114460 :=
  kwReject_sound check114460

#print axioms KW.root114460_lower
end KW
