module

public import SymPlGH.Core.PositiveAffineTorusRelation
public import SymPlGH.Problem.Paid.PaidActualGridFamily
public import SymPlGH.Problem.TorusPointPayment
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension

/-!
# Paying a positive algebraic point of the grid graph closure

A finite set of actual grid graphs tests the saturated relations of
the zero-free values. A positive point of the full affine closure
satisfies those relations. The genuine grid graphs and one product
specialization pay its physical lift together with the original
language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical BigOperators Matrix

variable {I K : Type} [Fintype I] [Field K] {n : ℕ}

/-- The binary matrices that are planar graph values over the grid tables `Y`. -/
abbrev ActualGridBinary (Y : Fin n → Matrix I I K) :=
  {Z // PlanarBinaryGraphValue (Set.range Y) Z}

/-- The grid binary values whose entries are all nonzero. -/
abbrev ActualGridUnitBinary (Y : Fin n → Matrix I I K) :=
  {Z : ActualGridBinary Y // ∀ i j, Z.val i j ≠ 0}

/-- All actual grid graph values, including singular supports. -/
def gridActualBinaryCoordinates (Y : Fin n → Matrix I I K) : Set (I × I → K) :=
  Set.range fun Z : ActualGridBinary Y => fun i => Z.val i.1 i.2

/-- The entries of a nowhere-zero grid binary value, as units. -/
def gridActualUnitTable {Y : Fin n → Matrix I I K} (Z : ActualGridUnitBinary Y) :
    I × I → Kˣ :=
  fun i => Units.mk0 (Z.val.val i.1 i.2) (Z.property i.1 i.2)

/-- A finite roster of actual grid unit binaries detects torsion of every torus character. -/
theorem exists_finiteActualGridTorusRoster (Y : Fin n → Matrix I I K) :
    ∃ (a : ℕ) (roster : Fin a → ActualGridUnitBinary Y),
      ∀ e : I × I → ℤ,
        (∀ i, IsOfFinOrder (torusCharacter e (gridActualUnitTable (roster i)))) ↔
          (∀ A : ActualGridUnitBinary Y, IsOfFinOrder (torusCharacter e (gridActualUnitTable A))) := by
  let values := Set.range (gridActualUnitTable (Y := Y))
  obtain ⟨T, tests⟩ := exists_finset_saturated_torus_tests values
  let index : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  choose actual read using (fun A : T => A.val.property)
  refine ⟨Fintype.card T, fun i => actual (index.symm i), fun e => ⟨?_,?_⟩⟩
  · intro finite Z
    apply (tests e).mp ?_ _ (Set.mem_range_self Z)
    intro A mem
    let a : T := ⟨A,mem⟩
    have value := finite (index a)
    change IsOfFinOrder (torusCharacter e (gridActualUnitTable (actual (index.symm (index a))))) at value
    rwa [index.symm_apply_apply, read a] at value
  · exact fun all i => all (actual (index.symm i))

variable {Q W : Type} {q b u dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- The torus character is one on a positive point of the grid closure. -/
theorem torusCharacter_eq_one_of_positiveGridClosure
    (F : ExactFieldPresentation) (Y : Fin n → Matrix I I F.K)
    (target : I × I → Qbarˣ)
    (positive : ∀ i, 0 < (qbarComplexEmbedding (target i : Qbar)).re)
    (real : ∀ i, ((qbarComplexEmbedding (target i : Qbar)).re : ℂ) =
      qbarComplexEmbedding (target i : Qbar))
    (member : (fun i => qbarComplexEmbedding (target i : Qbar)) ∈
      polynomialClosure ((fun x : I × I → F.K => fun i => F.complexEmbedding (x i)) ''
        gridActualBinaryCoordinates Y))
    (e : I × I → ℤ)
    (torsion : ∀ Z : ActualGridUnitBinary Y,
      IsOfFinOrder (torusCharacter e (gridActualUnitTable Z))) :
    torusCharacter e target = 1 := by
  let _ : NumberField F.K := F.numberField
  let lift := Units.map qbarComplexEmbedding.toMonoidHom
  have liftInj : Function.Injective lift := Units.map_injective qbarComplexEmbedding.injective
  apply liftInj
  rw [← torusCharacter_map, map_one]
  apply torusCharacter_eq_one_of_positiveClosure F.complexEmbedding (gridActualBinaryCoordinates Y)
    e ?_ (fun i => lift (target i)) positive real member
  intro a mem
  obtain ⟨Z,read⟩ := mem
  have live (i j : I) : Z.val i j ≠ 0 := by
    rw [show Z.val i j = (a (i,j) : F.K) from congrFun read (i,j)]
    exact Units.ne_zero (a (i,j))
  let V : ActualGridUnitBinary Y := ⟨Z,live⟩
  have eq : a = gridActualUnitTable V := by
    funext i
    apply Units.ext
    exact (congrFun read i).symm
  rw [eq]
  exact torsion V

set_option backward.isDefEq.respectTransparency false in
/-- From a positive algebraic point of the grid closure, pay its
literal table at every pair of colours of the chosen physical tag.
The finite roster and all original labels share the same query. -/
theorem exists_paidPositiveGridClosureLift
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → I) (width : ℕ) (positiveWidth : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix I I F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle)
    (target : I × I → Qbarˣ)
    (positive : ∀ i, 0 < (qbarComplexEmbedding (target i : Qbar)).re)
    (real : ∀ i, ((qbarComplexEmbedding (target i : Qbar)).re : ℂ) =
      qbarComplexEmbedding (target i : Qbar))
    (member : (fun i => qbarComplexEmbedding (target i : Qbar)) ∈
      polynomialClosure ((fun x : I × I → F.K => fun i => F.complexEmbedding (x i)) ''
        gridActualBinaryCoordinates Y)) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (c : ℕ) (M' : Fin c → Matrix (Fin q) (Fin q) G.K) (B' : Fin c → Fin dt → Fin dt → Prop)
      (keep : Fin b → Fin c) (newLabel : Fin c),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ l, M' (keep l) = (M l).map φ ∧ B' (keep l) = B l) ∧
      B' newLabel tag tag ∧
      (∀ x y : D tag, G.intoQbar (M' newLabel x.val y.val) =
        (target (projection x,projection y) : Qbar)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis M' (fun l x => φ (U l x))
        (fun _ => 1) D B' T qbits wbits oracle) := by
  obtain ⟨a,roster,tests⟩ := exists_finiteActualGridTorusRoster Y
  obtain ⟨c,M₀,B₀,keep,selected,retained,placed₀,read₀,⟨access⟩⟩ :=
    exists_paidActualGridFamily F M U D B T labels tag placed projection width positiveWidth fibres
      Y read paid (fun i => (roster i).val.val) (fun i => (roster i).val.property)
  let liftedPlaces (x y : Fin dt) := x = tag ∧ y = tag
  let lift := Units.map F.intoQbar.toMonoidHom
  let project (i : D tag × D tag) := (projection i.1,projection i.2)
  let tables (l : Fin a) (p : I × I) := lift (gridActualUnitTable (roster l) p)
  have exactRelations (e : I × I → ℤ) (equal : ∀ l, torusCharacter e (tables l) = 1) :
      torusCharacter e target = 1 := by
    apply torusCharacter_eq_one_of_positiveGridClosure F Y target positive real member e
    apply (tests e).mp
    intro i
    have liftInj : Function.Injective lift := Units.map_injective F.intoQbar.injective
    apply liftInj.isOfFinOrder_iff.mp
    have eq := equal i
    rw [show tables i = fun p => lift (gridActualUnitTable (roster i) p) from rfl,
      torusCharacter_map] at eq
    rw [eq]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩
  let source (l : Fin a) := tables l ∘ project
  have relations (e : D tag × D tag → ℤ) (equal : ∀ l, torusCharacter e (source l) = 1) :
      torusCharacter e (target ∘ project) = 1 := by
    rw [torusCharacter_comp]
    apply exactRelations
    intro l
    have eq := equal l
    rwa [show source l = tables l ∘ project from rfl, torusCharacter_comp] at eq
  have source_read (l : Fin a) (p : D tag × D tag) :
      (source l p : Qbar) = F.intoQbar (M₀ (selected l) p.1.val p.2.val) := by
    rw [read₀ l p.1 p.2]
    rfl
  obtain ⟨G,φ,table,fieldRead,tableRead,⟨allPaid⟩⟩ :=
    exists_fixedFieldTorusPointQuery F M₀ U (fun _ => 1) D B₀ T selected liftedPlaces
      (fun l x y ⟨hx,hy⟩ => by rw [hx,hy]; exact placed₀ l)
      (fun p : D tag × D tag => p.1.val) (fun p => p.2.val)
      source (target ∘ project) source_read relations access
  refine ⟨G,φ,c+1,appendOne (fun l x y => φ (M₀ l x y)) table,appendOne B₀ liftedPlaces,
    fun i => (keep i).castAdd 1,Fin.last c,fieldRead,fun i => ?_,?_,?_,?_⟩
  · simp only [appendOne_old,(retained i).1,(retained i).2,and_true]
    rfl
  · simp only [appendOne_aux,liftedPlaces,and_self]
  · intro x y
    simpa only [appendOne_aux,Function.comp_apply,project] using tableRead (x,y)
  · simpa only [map_one] using (show Nonempty _ from ⟨allPaid⟩)

end SymPlGH.TwoSorted
