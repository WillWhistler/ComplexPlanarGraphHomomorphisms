module

public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Decision.Compile.Bal.OddPal.RecordFibres

/-!
# The replica tests on the decoded values of the columns

Section 44 (the column test only at `V_{L,0}V_{L,0}`, encoded by `2h` copies of `V`, the column `(x_1,x_2)`
being the tensor of `h` copies of `e_{x_1}` followed by `h` copies of `e_{x_2}`, and both letters pulled back
before the scalar test; the ambient arrows are the spans of the native diagrams), Theorem 44.4 (every vector
of the certified space is in the span of native diagrams at the given boundary, since `A` there is ambient,
each column is a restricted actual map up to scale evaluated at the unit of its line, and the unit and its
adjoint, the free presentations and the decoding are native on the ambient legs), Section 15 (an actual tensor
is a member up to a nonzero scalar: the actual maps are spanned by the diagrams), and Lemma 41.2 (the tables
of the replica are the mixed replicas `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))` of the original tables).

At the inputs `I` of the odd column supply, the **decoded value** of a vector `v` of a realized carrier word `T` along
a natural map `f` from the image of `T` to the image of the tested carrier word `T₀ = W^{2h}` (`decodedAt`) is
`Π^† J₀^† (G(f) v)`: the vector `G(f) v` of the realized tested word, read by the adjoint of the encoding `J₀` of `T₀`
(Section 43) and pulled back by `Π = ι_{L,0} ⊗ ι_{L,0}` (Theorem 44.2), a flat column with `q²` rows (`testedDec`).

The decoded value of the column of every expression of the table, along every natural map to the tested word, lies in
the span of the mixed replica reads at the digit exponents `λ` of the native two-port tables of the original cyclic
datum (`odd_decoded_replica`). The argument is that of Theorem 44.4:

* the column is a native state of its word (`OddFibreRealization.palette`), and the realized natural map carries the
  native states of that word to those of the tested word (`OddFibreRealization.corner`), so the image of the column
  is a native state of the tested word (`natural_col_mem_natStates`);
* the decoded flat column of a native state of the tested word is the row-major chart of a generated state of the
  placed alphabet (`OddFibreRealization.chart`; Theorem 15.22: the actual states are spanned by the
  diagrams), which is a
  typed state on `V_ℓ V_ℓ'` since the specified maps of the alphabet are bank members at the charts
  (`BankLetters.chart_mul_mem_typed`); the flat matrix of such a typed state lies in the span of the two-port reads of
  the replica (`matFM_mem_span_isTwoPortRead`), hence in the span of the mixed replica reads of the native two-port
  tables (`mem_span_of_isTwoPortRead`); so every decoded native state of the tested word lies there
  (`testedDec_mem_span_mixedReads`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Diagram SymPlGH.Decision.Loops.Cut
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Compile.Bal.OrdPal (posRep)

universe u v

/-! ### Flat columns of images -/

section Flat

variable {α β : Type} [Fintype α] [Fintype β]

/-- The entry of a flat column at a row inside its box. -/
theorem vecFlat_apply (v : α → ℂ) {i : ℕ} (hi : i < Fintype.card α) :
    vecFlat v i 0 = v ((Fintype.equivFin α).symm ⟨i, hi⟩) := by
  unfold vecFlat
  exact dite_eq_left ⟨hi, rfl⟩

end Flat

/-! ### The decoding at the tested word -/

section Decoded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d} {G : BimFunctor d F}

/-- **The decoding at the tested word** (Theorem 44.2: both letters are pulled back before the scalar test;
Section 43, the encoding `J_X` of a carrier word): a flat column of the realized tested carrier word `T₀ = W^{2h}`, read
by the adjoint of the encoding `J₀` of `T₀` and pulled back by `Π = ι_{L,0} ⊗ ι_{L,0}`, as a linear map; its values
have `q²` rows, the coordinates of the two literal letters of the tested pair. -/
def testedDec (I : OddColumnInputs x c w Od G) : FM →ₗ[ℂ] FM :=
  (fmulL (litQ I.cc * litQ I.cc) (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length) 1
      (fadj (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length) (litQ I.cc * litQ I.cc)
        (testedPull I.cc I.iota))).comp
    (fmulL (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length)
      (Fintype.card (I.Gw.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))).bim.ι) 1
      (fadj (Fintype.card (I.Gw.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))).bim.ι)
        (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length)
        (wordEnc I.Gw I.D I.enc (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))))

/-- **The decoded value of a vector along a natural map to the tested word** (Section 44): for a natural map `f`
from the image of a carrier word `T` to the image of the tested carrier word `T₀ = W^{2h}` and a vector `v` of the
realized word of `T`, the vector `G(f) v` of the realized tested word (carried to the realizations of the words by the
unitaries `ψ`), read by the adjoint of the encoding `J₀` of `T₀` and pulled back by `Π = ι_{L,0} ⊗ ι_{L,0}`. -/
def decodedAt (I : OddColumnInputs x c w Od G) {T : List Bool}
    (f : I.E.obj (I.D.wordObj T) ⟶ I.E.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false)))
    (v : (I.Gw.obj (I.D.wordObj T)).bim.ι → ℂ) : FM :=
  fmul (litQ I.cc * litQ I.cc) (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length) 1
    (fadj (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length) (litQ I.cc * litQ I.cc)
      (testedPull I.cc I.iota))
    (fmul (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length)
      (Fintype.card (I.Gw.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))).bim.ι) 1
      (fadj (Fintype.card (I.Gw.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))).bim.ι)
        (litQ I.cc ^ (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false).length)
        (wordEnc I.Gw I.D I.enc (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false)))
      (vecFlat (mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ v)))

/-- The decoded value is the decoding of the flat column of `G(f) v`. -/
theorem decodedAt_eq (I : OddColumnInputs x c w Od G) {T : List Bool}
    (f : I.E.obj (I.D.wordObj T) ⟶ I.E.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false)))
    (v : (I.Gw.obj (I.D.wordObj T)).bim.ι → ℂ) :
    decodedAt I f v = testedDec I (vecFlat (mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ v)) :=
  rfl

/-- **The image of a column along a natural map is a native state of the target word** (Theorem 44.4: `A` there
is ambient, each column is a restricted actual map up to scale evaluated at the unit of its line; Section 15): the
column is a native state (the palette field), and the realized natural map carries the native states along (the corner
field). -/
theorem natural_col_mem_natStates (I : OddColumnInputs x c w Od G) {g : I.Tl.Gl}
    (e : LineExpr (I.Tl.lineData I.m I.ll (fun i => leafWordD I.cc (I.grp i)) I.lst) g) {T' : List Bool}
    (f : I.E.obj (I.D.wordObj e.wd) ⟶ I.E.obj (I.D.wordObj T')) (hf : ∀ y, (Od.Xs y).Natural f) :
    mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ (mat e.ev *ᵥ unitVec F) ∈ I.natStates T' :=
  I.fib.corner e.wd T' f hf _ (I.fib.palette g e)

/-- **The decoded native states of the tested word lie in the span of the mixed replica reads of the native two-port
tables** (Theorems 44.2 and 44.4; Section 15; Section 41, the synchronised power): the decoded flat column of a native
state is the chart of a generated state of the placed alphabet (the chart field), a typed state on `V_ℓ V_ℓ'` since the
specified maps of the alphabet are bank members at the charts; its flat matrix lies in the span of the two-port reads
of the replica, and every two-port read lies in the span of the mixed replica reads at `λ` of the native two-port
tables of the original. -/
theorem testedDec_mem_span_mixedReads (I : OddColumnInputs x c w Od G)
    {v : (I.Gw.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false))).bim.ι → ℂ}
    (hv : v ∈ I.natStates (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false)) :
    testedDec I (vecFlat v) ∈ Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)) := by
  obtain ⟨φ, hφ, hch⟩ := I.fib.chart v hv
  obtain ⟨ψ, hψ, hψe⟩ := exists_typed_of_eq I.fib.word (I.Bk.chart_mul_mem_typed I.mem hφ)
  have hdec : testedDec I (vecFlat v) = matFM ψ := by
    rw [hψe]
    exact hch
  rw [hdec]
  exact Submodule.span_le.2
    (fun _ hv => mem_span_of_isTwoPortRead I.rep I.roots I.coprime I.lam_pos (by norm_num) hv)
    (matFM_mem_span_isTwoPortRead I.Dr I.hq I.theta I.mirror I.hℓ I.hℓ' hψ)

/-- **The replica tests on the decoded values of the columns** (Section 44 and Theorem 41.3): for every expression
`e` of the table and every natural map `f` from the image of its word to the image of the tested carrier word
`T₀ = W^{2h}`, the decoded value `Π^† J₀^† G(f) col(e)` of its column lies in the span of the mixed replica reads at
the digit exponents `λ` of the native two-port tables of the original cyclic datum. -/
theorem odd_decoded_replica (I : OddColumnInputs x c w Od G) {g : I.Tl.Gl}
    (e : LineExpr (I.Tl.lineData I.m I.ll (fun i => leafWordD I.cc (I.grp i)) I.lst) g)
    (f : I.E.obj (I.D.wordObj e.wd) ⟶ I.E.obj (I.D.wordObj (List.replicate (2 * 2 ^ (I.cc.1 + 1)) false)))
    (hf : ∀ y, (Od.Xs y).Natural f) :
    decodedAt I f (mat e.ev *ᵥ unitVec F) ∈
      Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)) := by
  rw [decodedAt_eq]
  exact testedDec_mem_span_mixedReads I (natural_col_mem_natStates I e f hf)

end Decoded

end SymPlGH.Decision.Compile.Bal.OddCol
