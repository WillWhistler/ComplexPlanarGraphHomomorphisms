module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapWitness
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKernelLoop
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgFrames

/-!
# The links of the prefix witness of a type Q record from fibre readings

See Lemma 17.26 and Lemma 17.24.

For the kernels of the labelled atoms given by blocks of the atoms with references (`qKerL`), with labelled frames of
the blocks and of the pure cups and the loop average at one exterior label, fields of `QCapLinks` come from the
readings of the fibre and the value links of the templates:

* `qLinks_hk_of`: the trace kernel of a group step is a scaled reading, decided by a comparison template whose summed
  Q value is the four-copy comparison summed over the labels;
* `qLinks_htest_of`: a norm template whose summed Q value is the test of the next prefix decides the next norm;
* `qLastVal_eq_lvalB`, `qLinks_hKl_of`: the closed values are the labelled evaluations of the decorated expression
  of all the groups, and the kernel of their inner products is a scaled reading of the copy of that expression
  composed with the reflected other copy;
* `qValueSumL_ne_zero_of_one`: a template with the Q value one at every label never vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- **A template with the Q value one at every exterior label never vanishes.** -/
theorem qValueSumL_ne_zero_of_one {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
    (L : PlanarCounting.Statement.ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
    (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Bq : Type} (bq : BitEncoding Bq)
    (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
      (prodBitEncoding (finBitEncoding m) zBits))
    (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
      (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
    (κ : L.K →+* ℂ) (hnJ : 0 < nJ) (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq)
    (h : ∀ j, qValueL codeLetter L par Tab bq tabP qBitL j z t = 1) :
    qValueSumL codeLetter L par Tab bq tabP qBitL z t ≠ 0 := by
  unfold qValueSumL
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  intro h0
  have := congrArg κ h0
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
  omega

/-- **The copy `true` of a closed expression composed with the reflected copy `false`** reads at an exterior label the
product of the conjugate value of the copy `false` and the value of the copy `true`. -/
theorem lvalB_copies_closed {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
    {dim : Fin n → ℕ} {K : Type} [CommRing K] (σ : K →+* K)
    (blk : Bool → ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (E : PExpr A inp out [] []) (x : Λ) :
    lvalB (matRL σ (fun y : Bool × A => blk y.1 y.2))
        (PExpr.comp (PExpr.embedR (PExpr.copyAt true E)) (PExpr.reflectR (PExpr.copyAt false E)))
        (atLabel x, ()) (atLabel x, ()) =
      σ (lvalB (blk false) E (atLabel x, ()) (atLabel x, ())) * lvalB (blk true) E (atLabel x, ()) (atLabel x, ()) := by
  show ((lvalB _ (PExpr.reflectR (PExpr.copyAt false E)) * lvalB _ (PExpr.embedR (PExpr.copyAt true E)) :
    Matrix _ _ K) (atLabel x, ()) (atLabel x, ())) = _
  rw [lvalB_reflectR, lvalB_embedR, reflect_mul_closed_apply, lvalB_copyAt false _ E, lvalB_copyAt true _ E]

section Members

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] {κ : L.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

include hσ in
/-- **A norm template whose summed Q value is the test of the next prefix decides the next summed norm** (the field
`htest` of `QCapLinks` at one group). -/
theorem qLinks_htest_of (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    (testTj : QTemplateL m R nA nC Bq)
    (hval : ∀ (w : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ a : Fin kt → Fin D, qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) testTj =
        ∑ x : J₀, lvalB (matRL σ (Mo a))
          (.comp (PExpr.embedR (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
            (PExpr.reflectR (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (atLabel x, ()) (atLabel x, ()))
    (a : Fin kt → Fin D) :
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) testTj ≠ 0 ↔
      qNormL ρ (stdConfig ρ.words) (sOf ρ) σ (qKerL (N := N) (sOf ρ) Mo) groups (j + 1) a ≠ 0 := by
  obtain ⟨w, eb, hb⟩ := build_take_of_run ρ groups hrun (j + 1)
  have h := qNormL_eq_sum_test (P := L.toMatrixValuePresentation D) ρ (stdConfig ρ.words) (sOf ρ) σ hσ Mo groups
    (j + 1) eb hb a
  rw [hval w eb hb a]
  refine Iff.of_eq ?_
  congr 1
  exact h.symm

/-- **The closed values are the labelled evaluations of the decorated expression of all the groups** at the exterior
labels, for the kernels of the labelled atoms given by blocks. -/
theorem qLastVal_eq_lvalB (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    ∃ eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ ∧
      ∀ (z : Fin kt → Fin D) (x : J₀), qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups z x =
        lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
          (atLabel x, ()) (atLabel x, ()) := by
  obtain ⟨eb, hb⟩ := buildLayers_of_run ρ [.even] [] _ hrun
  refine ⟨eb, hb, fun z x => ?_⟩
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]
    exact hb
  unfold qLastVal
  rw [hb]
  dsimp only
  rw [lkval_prefix_forget_q ρ (stdConfig ρ.words) (sOf ρ) Mo groups groups.length eb hb' z,
    lvalB_eq_lkval (sOf ρ) (Mo z) (fun a => lkerL (sOf ρ) (Mo z a))
      (fun a p q y x => (lkerL_ofFn (sOf ρ) (Mo z a) p q y x).symm) _ (atLabel x) () (atLabel x) (), ofFn_atLabel]
  rfl

open Classical in
/-- **The kernel of the inner products of the vectors of closed values is a scaled fibre reading** (the field `hKl`
of `QCapLinks`; Lemma 17.26), through the loop average: the copy of the decorated expression of all the
groups composed with the reflected other copy reads at the exterior label `x` the product `σ(d_a(x)) d_b(x)`. -/
theorem qLinks_hKl_of {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    {S₀ : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (FA : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ S₀ kt Mo Wf)
    (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hS : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0), a ∈ S₀) :
    ∃ Kf : (Fin (kt + kt) → Fin D) → L.K,
      Kf ∈ (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO).scaled.functions (kt + kt) ∧
      ∀ a b, Kf (Fin.append a b) = ∑ x, σ (qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups a x) *
        qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups b x := by
  obtain ⟨eb, hb, hval⟩ := qLastVal_eq_lvalB ρ Mo groups hrun
  set E := decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0 with hE
  set X := PExpr.comp (PExpr.embedR (PExpr.copyAt true E)) (PExpr.reflectR (PExpr.copyAt false E)) with hX
  have hXS : ∀ y ∈ PExpr.atoms X, y ∈ reflSet {x : Bool × RefAtom (withReaders Tb.signature) | x.2 ∈ S₀} := by
    intro y hy
    simp only [hX, PExpr.atoms, List.mem_append, atoms_embedR, List.mem_map] at hy
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · rw [atoms_copyAt, List.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact hS eb hb a' ha'
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR _ y hy
      rw [atoms_copyAt, List.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact hS eb hb a' ha'
  refine ⟨_, sum_mem_scaled_of_loop hO (FA.copies.reflect hO) X hXS x₀ hL, fun a b => ?_⟩
  refine Finset.sum_congr rfl fun x _ => ?_
  have ha : halfTuple false (Fin.append a b) = a := funext fun i => Fin.append_left a b i
  have hb2 : halfTuple true (Fin.append a b) = b := funext fun i => Fin.append_right a b i
  refine (lvalB_copies_closed σ (fun c y => Mo (halfTuple c (Fin.append a b)) y) E x).trans ?_
  simp only [ha, hb2, hval a x, hval b x]

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
