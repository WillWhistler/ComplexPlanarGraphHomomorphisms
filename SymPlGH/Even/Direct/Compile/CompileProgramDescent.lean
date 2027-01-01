module

public import SymPlGH.Even.Direct.Compile.CompileProgramLens

/-!
# The descent of a cut as a program

See Lemma 14.34. The descent of a cut is a threaded fold of one step (`dstepProgram`) over
copies of the program and its lengths. Every number of a step is an address, a length, a field of a
node or a difference of these, and one step adds at most one wrap, so the state is bounded by a
quadratic polynomial in the input (`descent_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The bit encoding of a descent state. -/
abbrev DSB : BitEncoding DState := prodBitEncoding BB (prodBitEncoding (prodBitEncoding BB NB) (prodBitEncoding curB (listBitEncoding WrapB)))

/-- The list of an optional wrap. -/
def toListProgram {I : Type} {eI : BitEncoding I} (w : Program I (Option Wrap) eI (optionBitEncoding WrapB)) :
    Program I (List Wrap) eI (listBitEncoding WrapB) :=
  optCase w (0,0) ((singletonFramedList WrapB).comp (projectFirst WrapB eI)) (constant eI _ [])

/-- Running the program `toListProgram w` on `i` returns `(w.run i).toList`. -/
@[simp] theorem toListProgram_run {I : Type} {eI : BitEncoding I} (w : Program I (Option Wrap) eI (optionBitEncoding WrapB))
    (i : I) : (toListProgram w).run i = (w.run i).toList := by
  rw [toListProgram, optCase_run]
  cases w.run i <;> simp [constant_run, projectFirst_run]

/-- **One step of the descent**, input `(state, (ps, lens))`. -/
def dstepProgram : Program (DState × (DecoProgram × List ℕ)) DState (prodBitEncoding DSB PLB) DSB :=
  let I := prodBitEncoding DSB PLB
  let st : Program _ DState I DSB := projectFirst _ _
  let ctx : Program _ (DecoProgram × List ℕ) I PLB := projectSecond _ _
  let done : Program _ Bool I BB := (projectFirst BB _).comp st
  let sres : Program _ (Bool × ℕ) I (prodBitEncoding BB NB) := (projectFirst _ _).comp ((projectSecond BB _).comp st)
  let cur : Program _ (ℕ × ℕ × Bool) I curB := (projectFirst curB _).comp ((projectSecond _ _).comp ((projectSecond BB _).comp st))
  let acc : Program _ (List Wrap) I (listBitEncoding WrapB) :=
    (projectSecond curB _).comp ((projectSecond _ _).comp ((projectSecond BB _).comp st))
  let s : Program _ StepRes I sRB := stepProgram.comp (cur.fanout ctx)
  let sStop : Program _ Bool I BB := (projectFirst BB _).comp s
  let sRes : Program _ (Bool × ℕ) I (prodBitEncoding BB NB) := (projectFirst _ _).comp ((projectSecond BB _).comp s)
  let sNext : Program _ (ℕ × ℕ × Bool) I curB := (projectFirst curB _).comp ((projectSecond _ _).comp ((projectSecond BB _).comp s))
  let sWrap : Program _ (Option Wrap) I (optionBitEncoding WrapB) :=
    (projectSecond curB _).comp ((projectSecond _ _).comp ((projectSecond BB _).comp s))
  ifProgram done st
    (ifProgram sStop ((constant I BB true).fanout (sRes.fanout (cur.fanout acc)))
      ((constant I BB false).fanout (sres.fanout (sNext.fanout ((appendFramedList WrapB).comp (acc.fanout (toListProgram sWrap)))))))

/-- Running the program `dstepProgram` on `(st,(ps,lens))` returns `dstep ps (fun j => lens.getD j
0) st`. -/
theorem dstepProgram_run (st : DState) (ps : DecoProgram) (lens : List ℕ) :
    dstepProgram.run (st,(ps,lens)) = dstep ps (fun j => lens.getD j 0) st := by
  obtain ⟨d,r,⟨i,k,fr⟩,acc⟩ := st
  simp only [dstepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, stepProgram_run, toListProgram_run, appendFramedList_run]
  unfold dstep
  cases d <;> simp

/-! ## The size of the descent -/

/-- The numbers of a descent state have at most `m` bits. -/
def DOK (m : ℕ) (st : DState) : Prop :=
  natBitEncoding.size st.2.1.2 ≤ m ∧ natBitEncoding.size st.2.2.1.1 ≤ m ∧ natBitEncoding.size st.2.2.1.2.1 ≤ m ∧
    ∀ w ∈ st.2.2.2, natBitEncoding.size w.1 ≤ m ∧ natBitEncoding.size w.2 ≤ m

/-- The fields of the nodes of a program and its lengths have at most `m` bits. -/
def CtxOKd (m : ℕ) (ps : DecoProgram) (lens : List ℕ) : Prop :=
  natBitEncoding.size 3 ≤ m ∧ (∀ x ∈ ps, natBitEncoding.size (decoNodeCode x).2.1 ≤ m ∧
    natBitEncoding.size (decoNodeCode x).2.2.1 ≤ m) ∧ ∀ v ∈ lens, natBitEncoding.size v ≤ m

/-- A number at most `3` has bit size at most `m` when `3` does. -/
theorem small_le {m t : ℕ} (h : natBitEncoding.size 3 ≤ m) (ht : t ≤ 3) : natBitEncoding.size t ≤ m :=
  (natBitEncoding_size_mono ht).trans h

/-- A length read with default zero from bounded lengths is bounded. -/
theorem getD_ok {m : ℕ} {lens : List ℕ} (h3 : natBitEncoding.size 3 ≤ m) (h : ∀ v ∈ lens, natBitEncoding.size v ≤ m)
    (j : ℕ) : natBitEncoding.size (lens.getD j 0) ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : lens[j]? with
  | none => exact small_le h3 (Nat.zero_le 3)
  | some v => exact h v (List.mem_of_getElem? hj)

/-- The fields of a node read with default from a bounded program are bounded. -/
theorem node_ok {m : ℕ} {ps : DecoProgram} (h3 : natBitEncoding.size 3 ≤ m)
    (h : ∀ x ∈ ps, natBitEncoding.size (decoNodeCode x).2.1 ≤ m ∧ natBitEncoding.size (decoNodeCode x).2.2.1 ≤ m)
    (i : ℕ) : natBitEncoding.size (decoNodeCode (node ps i)).2.1 ≤ m ∧
      natBitEncoding.size (decoNodeCode (node ps i)).2.2.1 ≤ m := by
  unfold node
  rw [List.getD_eq_getElem?_getD]
  cases hj : ps[i]? with
  | none => exact ⟨small_le h3 (Nat.zero_le 3),small_le h3 (Nat.zero_le 3)⟩
  | some v => exact h v (List.mem_of_getElem? hj)

/-- Subtraction keeps the bit size bound. -/
theorem sub_ok {m a b : ℕ} (h : natBitEncoding.size a ≤ m) : natBitEncoding.size (a - b) ≤ m :=
  (natBitEncoding_size_mono (Nat.sub_le a b)).trans h

/-- The numbers of a step have at most `m` bits. -/
def StepOK (m : ℕ) (s : StepRes) : Prop :=
  natBitEncoding.size s.2.1.2 ≤ m ∧ natBitEncoding.size s.2.2.1.1 ≤ m ∧ natBitEncoding.size s.2.2.1.2.1 ≤ m ∧
    ∀ w ∈ s.2.2.2.toList, natBitEncoding.size w.1 ≤ m ∧ natBitEncoding.size w.2 ≤ m

/-- A stop result with a bounded address is bounded. -/
theorem stop_ok {m : ℕ} (e : Bool) {a : ℕ} (ha : natBitEncoding.size a ≤ m) (z : natBitEncoding.size 0 ≤ m) :
    StepOK m (stopR e a) :=
  ⟨ha,z,z,fun w hw => by simp at hw⟩

/-- A continuing result with bounded fields is bounded. -/
theorem go_ok {m : ℕ} {j k : ℕ} (fr : Bool) {w : Option Wrap} (hj : natBitEncoding.size j ≤ m)
    (hk : natBitEncoding.size k ≤ m) (z : natBitEncoding.size 0 ≤ m)
    (hw : ∀ x ∈ w.toList, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2 ≤ m) :
    StepOK m (goR j k fr w) :=
  ⟨z,hj,hk,hw⟩

/-- The absent wrap has no fields, so all of its fields are bounded. -/
theorem none_ok {m : ℕ} : ∀ x ∈ (none : Option Wrap).toList, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2 ≤ m := by
  simp

/-- A wrap with bounded fields has bounded fields. -/
theorem some_ok {m t a : ℕ} (ht : natBitEncoding.size t ≤ m) (ha : natBitEncoding.size a ≤ m) :
    ∀ x ∈ (some (t,a) : Option Wrap).toList, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2 ≤ m := by
  intro x hx
  simp only [Option.toList_some, List.mem_singleton] at hx
  subst hx
  exact ⟨ht,ha⟩

/-- One step of the descent with a bounded context gives a bounded result. -/
theorem stepProgram_ok {m : ℕ} {ps : DecoProgram} {lens : List ℕ} (hc : CtxOKd m ps lens) {i k : ℕ} {fr : Bool}
    (hi : natBitEncoding.size i ≤ m) (hk : natBitEncoding.size k ≤ m) :
    StepOK m (stepP ps (fun j => lens.getD j 0) i k fr) := by
  obtain ⟨h3,hn,hl⟩ := hc
  have z := small_le h3 (Nat.zero_le 3)
  have nf := node_ok h3 hn i
  have gl := getD_ok h3 hl
  unfold stepP
  by_cases c1 : (fr && decide ((fun j => lens.getD j 0) i ≤ k)) = true
  · simp only [c1, ↓reduceIte]; exact stop_ok _ hi z
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : (!fr && decide (k = 0)) = true
  · simp only [c2, ↓reduceIte]; exact stop_ok _ hi z
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : (!fr && decide ((fun j => lens.getD j 0) i ≤ k)) = true
  · simp only [c3, ↓reduceIte]; exact stop_ok _ z z
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  revert nf
  cases node ps i with
  | empty => intro _; exact stop_ok _ hi z
  | letter p => intro _; dsimp only; split_ifs; exact stop_ok _ z z; exact stop_ok _ hi z
  | cat l r =>
    intro nf
    simp only [decoNodeCode] at nf
    dsimp only
    split_ifs
    · exact go_ok _ nf.1 hk z none_ok
    · exact go_ok _ nf.2 (sub_ok hk) z (some_ok (small_le h3 (Nat.zero_le 3)) nf.1)
    · exact go_ok _ nf.2 (sub_ok hk) z none_ok
    · exact go_ok _ nf.1 hk z (some_ok (small_le h3 (by norm_num)) nf.2)
    · exact go_ok _ nf.1 hk z none_ok
    · exact go_ok _ nf.2 hk z none_ok
    · exact stop_ok _ hi z
  | dual j =>
    intro nf
    simp only [decoNodeCode] at nf
    dsimp only
    split_ifs
    · exact go_ok _ nf.1 (sub_ok (gl j)) z (some_ok (small_le h3 (by norm_num)) z)
    · exact stop_ok _ hi z
  | deco h j =>
    intro nf
    simp only [decoNodeCode] at nf
    dsimp only
    split_ifs
    · exact go_ok _ nf.2 hk z (some_ok h3 nf.1)
    · exact stop_ok _ hi z

end SymPlGH.Record.Direct.CompileProg
