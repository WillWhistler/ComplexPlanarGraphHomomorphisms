module

public import SymPlGH.Hardness.Ordinary.ClassPalette
public import SymPlGH.Hardness.Ordinary.ScalarTheorem
public import SymPlGH.Problem.Paid.PaidActualGridGadget
public import SymPlGH.Problem.Actual.ActualFullDomainPayment
public import SymPlGH.Problem.Paid.PaidPositiveGridClosure

/-!
# Adjoinable class matrices of an ordinary sheet

Section 18, for binaries on the
class alphabet of a lift `L`. `ClassAdjoinable P L R` holds for the
class matrices `R` (read in `Qbar`) obtained by finitely many of the
following steps:

* an actual even binary `T ∈ Lib P L 0 0`, read on classes and scaled;
* the value of a plane two-terminal network whose edges carry class
  matrices already obtained (series, parallel and diamond compositions
  are instances);
* a class matrix whose pullback is the value of a plane two-terminal
  network on physical colours whose edges carry the edge of `P` or
  pullbacks of class matrices already obtained (the diamond of Section 34
  is an instance);
* a point with real positive entries of the closure of the network
  values over class matrices already obtained (points of the closure of
  a stacking monoid or of Hadamard powers with positive entries are
  instances);
* a point, real and positive on a support `S` and zero off it, of the
  closure (on `S`) of the network values with support exactly `S` over
  class matrices already obtained (points of the closure of a stacking
  monoid whose words share one zero pattern are instances);
* a table that vanishes where an obtained `A` vanishes and has product
  maps from `A` (the points of the closure of the Hadamard powers of `A`
  given by a zero-preserving specialization, Section 18).

**The carrying theorem** (`ClassAdjoinable.exists_palette`): every adjoinable
class matrix is carried, as its pullback `R(i(x), i(y))` to physical
colours, by a class palette extending any palette that carries the edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.TwoTerminal
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open scoped Classical

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The pullback of a class matrix to physical colours. -/
def classPullback (R : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  fun x y => R (L.rowClass x) (L.rowClass y)

/-- The physical edge read in `Qbar`. -/
def edgeQbar (P : Presentation q) : Matrix (Fin q) (Fin q) Qbar :=
  fun x y => P.field.intoQbar (P.interaction.table x y)

/-- The value of a plane two-terminal network on the class alphabet whose
edges carry members of the family `Rs`, with unit internal weights and no
scalar. -/
def ClassNetworkValue {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (N : Matrix (Fin L.order) (Fin L.order) Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : TwoTerminal V E), PlanarEdgeGadget G ∧
    ∃ W : E → Matrix (Fin L.order) (Fin L.order) Qbar, (∀ e, W e ∈ Set.range Rs) ∧
      N = coloredSignature G W (fun _ => 1)

/-- Complex coordinates of a class matrix. -/
def classCoordinates (N : Matrix (Fin L.order) (Fin L.order) Qbar) :
    Fin L.order × Fin L.order → ℂ :=
  fun p => SymPlGH.Bridge.qbarComplexEmbedding (N p.1 p.2)

/-- **Adjoinable class matrices** (Section 18 on the class alphabet). -/
inductive ClassAdjoinable : Matrix (Fin L.order) (Fin L.order) Qbar → Prop
  | actual {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) (c : Qbar) :
      ClassAdjoinable (c • (res P L T).map P.field.intoQbar)
  | network {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
      (hRs : ∀ i, ClassAdjoinable (Rs i)) {N : Matrix (Fin L.order) (Fin L.order) Qbar}
      (hN : PlanarBinaryGraphValue (Set.range Rs) N) : ClassAdjoinable N
  | physicalNetwork {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
      (hRs : ∀ i, ClassAdjoinable (Rs i)) {R : Matrix (Fin L.order) (Fin L.order) Qbar}
      (hN : PlanarBinaryGraphValue
        (insert (edgeQbar P) (Set.range fun i => classPullback L (Rs i))) (classPullback L R)) :
      ClassAdjoinable R
  | positiveClosure {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
      (hRs : ∀ i, ClassAdjoinable (Rs i)) {Z : Matrix (Fin L.order) (Fin L.order) Qbar}
      (positive : ∀ a b, 0 < (SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re)
      (real : ∀ a b, ((SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re : ℂ) =
        SymPlGH.Bridge.qbarComplexEmbedding (Z a b))
      (member : classCoordinates L Z ∈ SymPlGH.polynomialClosure
        (classCoordinates L '' {N | ClassNetworkValue L Rs N})) : ClassAdjoinable Z
  | supportClosure {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
      (hRs : ∀ i, ClassAdjoinable (Rs i)) (S : Fin L.order → Fin L.order → Prop)
      {Z : Matrix (Fin L.order) (Fin L.order) Qbar} (zero : ∀ a b, ¬ S a b → Z a b = 0)
      (positive : ∀ a b, S a b → 0 < (SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re)
      (real : ∀ a b, S a b → ((SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re : ℂ) =
        SymPlGH.Bridge.qbarComplexEmbedding (Z a b))
      (member : (fun p : {p : Fin L.order × Fin L.order // S p.1 p.2} =>
          SymPlGH.Bridge.qbarComplexEmbedding (Z p.1.1 p.1.2)) ∈ SymPlGH.polynomialClosure
        ((fun N : Matrix (Fin L.order) (Fin L.order) Qbar =>
            fun p : {p : Fin L.order × Fin L.order // S p.1 p.2} =>
              SymPlGH.Bridge.qbarComplexEmbedding (N p.1.1 p.1.2)) ''
          {N | ClassNetworkValue L Rs N ∧ ∀ a b, N a b ≠ 0 ↔ S a b})) : ClassAdjoinable Z
  | compatible {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable A)
      (hzero : ∀ a b, A a b = 0 → B a b = 0)
      (hcompat : Compatible (fun p : Fin L.order × Fin L.order => A p.1 p.2)
        (fun p : Fin L.order × Fin L.order => B p.1 p.2)) : ClassAdjoinable B

namespace ClassPalette

variable {L}

/-- The fibres of the class map on the full domain of a palette. -/
theorem card_fibre (Pal : ClassPalette P) (a : Fin L.order) :
    Nat.card {x : Pal.dom Pal.tag // L.rowClass x.val = a} = L.rowSize := by
  let e : {x : Pal.dom Pal.tag // L.rowClass x.val = a} ≃ {x : Fin q // L.rowClass x = a} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, by rw [Pal.full]; trivial⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  convert L.row_card a

/-- **A palette carrying every member of a finite family**. -/
theorem exists_carries_family {n : ℕ} (A : Fin n → Matrix (Fin q) (Fin q) Qbar)
    (step : ∀ i (Pal : ClassPalette P), Pal.Carries (edgeQbar P) →
      ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (A i))
    (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P)) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ ∀ i, Pal'.Carries (A i) := by
  induction n with
  | zero => exact ⟨Pal, Extends.refl Pal, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Pal₁, ext₁, h₁⟩ := ih (fun i => A i.castSucc) (fun i => step i.castSucc)
    obtain ⟨Pal₂, ext₂, h₂⟩ := step (Fin.last n) Pal₁ (ext₁ _ hedge)
    refine ⟨Pal₂, ext₁.trans ext₂, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h₂
    · exact ext₂ _ (h₁ j)

/-- The palette assembled from a two-label payment. -/
def appendTwo (Pal : ClassPalette P) (M' : Fin (Pal.b + 1 + 1) → Matrix (Fin q) (Fin q) Pal.F.K)
    (access : Nonempty (DomainProductQuery Pal.F.planarHomBasis M' Pal.U (fun _ => 1) Pal.dom
      (appendOne (appendOne Pal.B (fun x y => x = Pal.tag ∧ y = Pal.tag))
        (fun x y => x = Pal.tag ∧ y = Pal.tag)) Pal.T
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P))) : ClassPalette P where
  F := Pal.F
  lift := Pal.lift
  lift_qbar := Pal.lift_qbar
  b := Pal.b + 1 + 1
  u := Pal.u
  dt := Pal.dt
  M := M'
  U := Pal.U
  dom := Pal.dom
  B := appendOne (appendOne Pal.B (fun x y => x = Pal.tag ∧ y = Pal.tag))
    (fun x y => x = Pal.tag ∧ y = Pal.tag)
  T := Pal.T
  tag := Pal.tag
  full := Pal.full
  access := access

/-- Appending two binaries to a class palette, keeping the old ones, extends the palette. -/
theorem appendTwo_extends (Pal : ClassPalette P)
    (M' : Fin (Pal.b + 1 + 1) → Matrix (Fin q) (Fin q) Pal.F.K)
    (retained : ∀ l, M' ((l.castAdd 1).castAdd 1) = Pal.M l) (access) :
    Pal.Extends (Pal.appendTwo M' access) := by
  rintro A ⟨l, hl, read⟩
  refine ⟨(l.castAdd 1).castAdd 1, ?_, fun x y => ?_⟩
  · change appendOne (appendOne Pal.B _) _ ((l.castAdd 1).castAdd 1) Pal.tag Pal.tag
    simpa only [appendOne_old] using hl
  · change Pal.F.intoQbar (M' _ x y) = _
    rw [retained]
    exact read x y

/-- A palette with two appended binaries carries every matrix that its last binary reads to. -/
theorem appendTwo_carries (Pal : ClassPalette P)
    (M' : Fin (Pal.b + 1 + 1) → Matrix (Fin q) (Fin q) Pal.F.K) (access)
    (A : Matrix (Fin q) (Fin q) Qbar)
    (read : ∀ x y, Pal.F.intoQbar (M' (Fin.last (Pal.b + 1)) x y) = A x y) :
    (Pal.appendTwo M' access).Carries A := by
  refine ⟨Fin.last (Pal.b + 1), ?_, read⟩
  change appendOne (appendOne Pal.B _) (fun x y => x = Pal.tag ∧ y = Pal.tag)
    (Fin.last (Pal.b + 1)) Pal.tag Pal.tag
  simp only [appendOne_aux, and_self]

/-- A carried pullback is read by class matrices in the palette field. -/
theorem exists_classRead (Pal : ClassPalette P) {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (h : Pal.Carries (classPullback L R)) :
    ∃ l, Pal.B l Pal.tag Pal.tag ∧ ∃ Y : Matrix (Fin L.order) (Fin L.order) Pal.F.K,
      (∀ x y, Pal.M l x y = Y (L.rowClass x) (L.rowClass y)) ∧
      ∀ a b, Pal.F.intoQbar (Y a b) = R a b := by
  obtain ⟨l, hl, read⟩ := h
  refine ⟨l, hl, fun a b => Pal.M l (classRep P L a) (classRep P L b), fun x y => ?_,
    fun a b => ?_⟩
  · apply Pal.F.intoQbar.injective
    rw [read, read]
    simp only [classPullback, classRep_spec]
  · rw [read]
    simp only [classPullback, classRep_spec]

/-- **Paying a class network**: a plane network over carried class
matrices is carried. -/
theorem exists_network (Pal : ClassPalette P) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hRs : ∀ i, Pal.Carries (classPullback L (Rs i)))
    {N : Matrix (Fin L.order) (Fin L.order) Qbar} (hN : PlanarBinaryGraphValue (Set.range Rs) N) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L N) := by
  obtain ⟨V, E, _, _, G, plane, W, hW, c, rfl⟩ := hN
  obtain ⟨Pal₁, ext₁, hc⟩ := Pal.exists_extendConstants {(c : Qbar)}
  obtain ⟨k, hk⟩ := hc c (Finset.mem_singleton_self _)
  have hRs₁ : ∀ i, Pal₁.Carries (classPullback L (Rs i)) := fun i => ext₁ _ (hRs i)
  choose l hl Y readY valY using fun i => Pal₁.exists_classRead (hRs₁ i)
  choose label hlabel using hW
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hk
    exact c.ne_zero hk.symm
  let Z : Matrix (Fin L.order) (Fin L.order) Pal₁.F.K :=
    k • coloredSignature G (fun e => Y (label e)) (fun _ => 1)
  have actual : PlanarBinaryGraphValue (Set.range Y) Z :=
    ⟨V, E, inferInstance, inferInstance, G, plane, fun e => Y (label e),
      fun e => ⟨label e, rfl⟩, Units.mk0 k hk0, rfl⟩
  obtain ⟨access⟩ := Pal₁.access
  obtain ⟨M', retained, read, ⟨paid⟩⟩ := TwoSorted.exists_paidActualGridGadget Pal₁.F Pal₁.M
    Pal₁.U Pal₁.dom Pal₁.B Pal₁.T l Pal₁.tag hl (fun x => L.rowClass x.val) L.rowSize
    L.rowSize_pos (Pal₁.card_fibre) Y (fun i x y => readY i x.val y.val) access Z actual
  refine ⟨Pal₁.appendTwo M' ⟨paid⟩, ext₁.trans (Pal₁.appendTwo_extends M' retained _),
    Pal₁.appendTwo_carries M' _ _ fun x y => ?_⟩
  have hx : x ∈ Pal₁.dom Pal₁.tag := by rw [Pal₁.full]; trivial
  have hy : y ∈ Pal₁.dom Pal₁.tag := by rw [Pal₁.full]; trivial
  rw [read ⟨x, hx⟩ ⟨y, hy⟩]
  simp only [Z, classPullback, Matrix.smul_apply, smul_eq_mul, map_mul, hk,
    map_coloredSignature, map_one]
  congr 1
  congr 1
  funext e a b
  rw [valY, hlabel]

/-- **Paying an actual even binary**, read on classes. -/
theorem exists_actual (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P))
    {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧
      Pal'.Carries (classPullback L ((res P L T).map P.field.intoQbar)) := by
  obtain ⟨l, hl, read⟩ := hedge
  have hM (x y : Fin q) : Pal.M l x y = Pal.lift (P.interaction.table x y) := by
    apply Pal.F.intoQbar.injective
    rw [read, Pal.lift_qbar]
    rfl
  have actual : PlanarBinaryGraphValue (Set.range (Pal.M ∘ fun _ : Fin 1 => l))
      (T.map Pal.lift.toRingHom) := by
    refine hT.1.map Pal.lift.toRingHom ?_
    intro W hW
    refine ⟨Pal.M l, ⟨0, rfl⟩, 1, ?_⟩
    rw [Set.mem_singleton_iff.mp hW]
    ext x y
    simp only [Matrix.map_apply, Units.val_one, one_smul, edge, Matrix.of_apply, hM]
    rfl
  obtain ⟨access⟩ := Pal.access
  obtain ⟨N, retained, last, ⟨paid⟩⟩ := exists_paidActualFullDomainBinaryGadget Pal.F Pal.M Pal.U
    Pal.dom Pal.B Pal.T (fun _ : Fin 1 => l) Pal.tag Pal.full (fun _ => hl) _ actual access
  refine ⟨Pal.appendTwo N ⟨paid⟩, Pal.appendTwo_extends N retained _,
    Pal.appendTwo_carries N _ _ fun x y => ?_⟩
  rw [last]
  simp only [Matrix.map_apply, classPullback]
  change Pal.F.intoQbar (Pal.lift (T x y)) = _
  rw [Pal.lift_qbar, eq_res_of_even hT.2.1 hT.2.2 x y]

/-- **Paying a physical network** over the edge and carried pullbacks. -/
theorem exists_physicalNetwork (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P)) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hRs : ∀ i, Pal.Carries (classPullback L (Rs i))) {N : Matrix (Fin q) (Fin q) Qbar}
    (hN : PlanarBinaryGraphValue
      (insert (edgeQbar P) (Set.range fun i => classPullback L (Rs i))) N) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries N := by
  obtain ⟨V, E, _, _, G, plane, W, hW, c, rfl⟩ := hN
  obtain ⟨Pal₁, ext₁, hc⟩ := Pal.exists_extendConstants {(c : Qbar)}
  obtain ⟨k, hk⟩ := hc c (Finset.mem_singleton_self _)
  let tables : Fin (n + 1) → Matrix (Fin q) (Fin q) Qbar :=
    Fin.cases (edgeQbar P) fun i => classPullback L (Rs i)
  have carried : ∀ j, Pal₁.Carries (tables j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ext₁ _ hedge
    · exact ext₁ _ (hRs i)
  choose l hl read using carried
  have member (e : E) : ∃ j, W e = tables j := by
    rcases hW e with h | ⟨i, h⟩
    · exact ⟨0, h⟩
    · exact ⟨i.succ, h.symm⟩
  choose label hlabel using member
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hk
    exact c.ne_zero hk.symm
  let Z : Matrix (Fin q) (Fin q) Pal₁.F.K :=
    k • coloredSignature G (fun e => Pal₁.M (l (label e))) (fun _ => 1)
  have actual : PlanarBinaryGraphValue (Set.range (Pal₁.M ∘ l)) Z :=
    ⟨V, E, inferInstance, inferInstance, G, plane, fun e => Pal₁.M (l (label e)),
      fun e => ⟨label e, rfl⟩, Units.mk0 k hk0, rfl⟩
  obtain ⟨access⟩ := Pal₁.access
  obtain ⟨M', retained, last, ⟨paid⟩⟩ := exists_paidActualFullDomainBinaryGadget Pal₁.F Pal₁.M
    Pal₁.U Pal₁.dom Pal₁.B Pal₁.T l Pal₁.tag Pal₁.full hl Z actual access
  refine ⟨Pal₁.appendTwo M' ⟨paid⟩, ext₁.trans (Pal₁.appendTwo_extends M' retained _),
    Pal₁.appendTwo_carries M' _ _ fun x y => ?_⟩
  rw [last]
  simp only [Z, Matrix.smul_apply, smul_eq_mul, map_mul, hk, map_coloredSignature, map_one]
  congr 1
  congr 1
  funext e a b
  rw [read, hlabel]

/-- **Paying a positive closure point** of the class networks over
carried class matrices (`exists_paidPositiveGridClosureLift`). -/
theorem exists_positiveClosure (Pal : ClassPalette P) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hRs : ∀ i, Pal.Carries (classPullback L (Rs i))) {Z : Matrix (Fin L.order) (Fin L.order) Qbar}
    (positive : ∀ a b, 0 < (SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re)
    (real : ∀ a b, ((SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re : ℂ) =
      SymPlGH.Bridge.qbarComplexEmbedding (Z a b))
    (member : classCoordinates L Z ∈ SymPlGH.polynomialClosure
      (classCoordinates L '' {N | ClassNetworkValue L Rs N})) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L Z) := by
  choose l hl Y readY valY using fun i => Pal.exists_classRead (hRs i)
  have hne (a b : Fin L.order) : Z a b ≠ 0 := by
    intro h0
    have := positive a b
    rw [h0, map_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  let target : Fin L.order × Fin L.order → Qbarˣ := fun p => Units.mk0 (Z p.1 p.2) (hne p.1 p.2)
  have sub : classCoordinates L '' {N | ClassNetworkValue L Rs N} ⊆
      (fun x : Fin L.order × Fin L.order → Pal.F.K => fun i => Pal.F.complexEmbedding (x i)) ''
        TwoSorted.gridActualBinaryCoordinates Y := by
    rintro _ ⟨N, ⟨V, E, _, _, G, plane, W, hW, rfl⟩, rfl⟩
    choose label hlabel using hW
    let Z' : Matrix (Fin L.order) (Fin L.order) Pal.F.K :=
      coloredSignature G (fun e => Y (label e)) (fun _ => 1)
    have actual : PlanarBinaryGraphValue (Set.range Y) Z' :=
      ⟨V, E, inferInstance, inferInstance, G, plane, fun e => Y (label e),
        fun e => ⟨label e, rfl⟩, 1, by rw [Units.val_one, one_smul]⟩
    refine ⟨fun p => Z' p.1 p.2, ⟨⟨Z', actual⟩, rfl⟩, ?_⟩
    have hW' : (fun e a b => Pal.F.intoQbar (Y (label e) a b)) = W := by
      funext e a b
      rw [valY, hlabel]
    funext p
    change SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar (Z' p.1 p.2)) = _
    simp only [Z', classCoordinates]
    rw [map_coloredSignature, hW']
    simp only [map_one]
  obtain ⟨access⟩ := Pal.access
  obtain ⟨G, φ, c, M', B', keep, newLabel, hφ, hkeep, hplaced, hread, ⟨paid⟩⟩ :=
    TwoSorted.exists_paidPositiveGridClosureLift Pal.F Pal.M Pal.U Pal.dom Pal.B Pal.T l Pal.tag hl
      (fun x => L.rowClass x.val) L.rowSize L.rowSize_pos Pal.card_fibre Y
      (fun i x y => readY i x.val y.val) access target (fun p => positive p.1 p.2)
      (fun p => real p.1 p.2) (SymPlGH.polynomialClosure_mono sub member)
  refine ⟨{ F := G, lift := φ.comp Pal.lift,
             lift_qbar := fun x => (hφ _).trans (Pal.lift_qbar x),
             b := c, u := Pal.u, dt := Pal.dt, M := M', U := fun i x => φ (Pal.U i x),
             dom := Pal.dom, B := B', T := Pal.T, tag := Pal.tag, full := Pal.full,
             access := ⟨paid⟩ }, ?_, ?_⟩
  · rintro A ⟨m, hm, read⟩
    refine ⟨keep m, ?_, fun x y => ?_⟩
    · change B' (keep m) Pal.tag Pal.tag
      rw [(hkeep m).2]
      exact hm
    · change G.intoQbar (M' (keep m) x y) = _
      rw [(hkeep m).1]
      exact (hφ _).trans (read x y)
  · refine ⟨newLabel, hplaced, fun x y => ?_⟩
    have hx : x ∈ Pal.dom Pal.tag := by rw [Pal.full]; trivial
    have hy : y ∈ Pal.dom Pal.tag := by rw [Pal.full]; trivial
    exact hread ⟨x, hx⟩ ⟨y, hy⟩

/-- A palette carrying every member of a finite family, while an
invariant preserved by extension holds. -/
theorem exists_carries_family_inv {n : ℕ} (A : Fin n → Matrix (Fin q) (Fin q) Qbar)
    (inv : ClassPalette P → Prop) (inv_ext : ∀ Pal Pal' : ClassPalette P, Pal.Extends Pal' → inv Pal → inv Pal')
    (step : ∀ i (Pal : ClassPalette P), inv Pal →
      ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (A i))
    (Pal : ClassPalette P) (h : inv Pal) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ ∀ i, Pal'.Carries (A i) := by
  induction n with
  | zero => exact ⟨Pal, Extends.refl Pal, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Pal₁, ext₁, h₁⟩ := ih (fun i => A i.castSucc) (fun i => step i.castSucc)
    obtain ⟨Pal₂, ext₂, h₂⟩ := step (Fin.last n) Pal₁ (inv_ext _ _ ext₁ h)
    refine ⟨Pal₂, ext₁.trans ext₂, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h₂
    · exact ext₂ _ (h₁ j)

/-- Every class network over carried matrices has a reading in the
palette field. -/
theorem exists_fieldNetwork (Pal : ClassPalette P) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (Y : Fin n → Matrix (Fin L.order) (Fin L.order) Pal.F.K)
    (valY : ∀ i a b, Pal.F.intoQbar (Y i a b) = Rs i a b)
    {N : Matrix (Fin L.order) (Fin L.order) Qbar} (hN : ClassNetworkValue L Rs N) :
    ∃ Z' : Matrix (Fin L.order) (Fin L.order) Pal.F.K, ∀ a b, Pal.F.intoQbar (Z' a b) = N a b := by
  obtain ⟨V, E, _, _, G, -, W, hW, rfl⟩ := hN
  choose label hlabel using hW
  refine ⟨coloredSignature G (fun e => Y (label e)) (fun _ => 1), fun a b => ?_⟩
  have hW' : (fun e a b => Pal.F.intoQbar (Y (label e) a b)) = W := by
    funext e a b
    rw [valY, hlabel]
  rw [map_coloredSignature, hW']
  simp only [map_one]

/-- **Paying a point positive on a common support** of the class networks
with that support over carried class matrices: the Laurent relations of a
finite roster of networks on the support, the payment of the roster, and a
product specialization by characters vanishing at zero. -/
theorem exists_supportClosure (Pal : ClassPalette P) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hRs : ∀ i, Pal.Carries (classPullback L (Rs i)))
    (S : Fin L.order → Fin L.order → Prop) {Z : Matrix (Fin L.order) (Fin L.order) Qbar}
    (zero : ∀ a b, ¬ S a b → Z a b = 0)
    (positive : ∀ a b, S a b → 0 < (SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re)
    (real : ∀ a b, S a b → ((SymPlGH.Bridge.qbarComplexEmbedding (Z a b)).re : ℂ) =
      SymPlGH.Bridge.qbarComplexEmbedding (Z a b))
    (member : (fun p : {p : Fin L.order × Fin L.order // S p.1 p.2} =>
        SymPlGH.Bridge.qbarComplexEmbedding (Z p.1.1 p.1.2)) ∈ SymPlGH.polynomialClosure
      ((fun N : Matrix (Fin L.order) (Fin L.order) Qbar =>
          fun p : {p : Fin L.order × Fin L.order // S p.1 p.2} =>
            SymPlGH.Bridge.qbarComplexEmbedding (N p.1.1 p.1.2)) ''
        {N | ClassNetworkValue L Rs N ∧ ∀ a b, N a b ≠ 0 ↔ S a b})) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L Z) := by
  classical
  let Is := {p : Fin L.order × Fin L.order // S p.1 p.2}
  let K := Pal.F.K
  let _ : NumberField K := Pal.F.numberField
  choose l hl Y readY valY using fun i => Pal.exists_classRead (hRs i)
  -- the networks with support `S`, read in the palette field
  let Net : Set (Matrix (Fin L.order) (Fin L.order) Qbar) :=
    {N | ClassNetworkValue L Rs N ∧ ∀ a b, N a b ≠ 0 ↔ S a b}
  let NetF : Set (Is → K) :=
    {u | ∃ N ∈ Net, ∀ p : Is, Pal.F.intoQbar (u p) = N p.1.1 p.1.2}
  have memberF : (fun p : Is => SymPlGH.Bridge.qbarComplexEmbedding (Z p.1.1 p.1.2)) ∈
      SymPlGH.polynomialClosure ((fun u : Is → K => fun p => Pal.F.complexEmbedding (u p)) '' NetF) := by
    refine SymPlGH.polynomialClosure_mono ?_ member
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨Z', hZ'⟩ := Pal.exists_fieldNetwork Rs Y valY hN.1
    refine ⟨fun p => Z' p.1.1 p.1.2, ⟨N, hN, fun p => hZ' _ _⟩, ?_⟩
    funext p
    change SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar _) = _
    rw [hZ']
  -- the set is not empty
  have nonempty : NetF.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 := (SymPlGH.mem_polynomialClosure_iff _ _).mp memberF 1 (by
      rintro y ⟨u, hu, -⟩
      rw [hempty] at hu
      exact hu.elim)
    simp at h1
  obtain ⟨u₀, hu₀⟩ := nonempty
  have unitF (u : Is → K) (hu : u ∈ NetF) (p : Is) : u p ≠ 0 := by
    obtain ⟨N, hN, read⟩ := hu
    intro h0
    have := read p
    rw [h0, map_zero] at this
    exact (hN.2 _ _).mpr p.2 this.symm
  let unitsOf (u : Is → K) (hu : u ∈ NetF) : Is → Kˣ := fun p => Units.mk0 (u p) (unitF u hu p)
  let G' : Set (Is → Kˣ) := {v | (fun p => (v p : K)) ∈ NetF}
  obtain ⟨Tset, tests⟩ := SymPlGH.exists_finset_saturated_torus_tests G'
  -- the roster: the tests and one more member
  let Roster := Option Tset
  let rosterUnits : Roster → (Is → Kˣ) := fun r => match r with
    | none => unitsOf u₀ hu₀
    | some t => t.val.val
  have rosterMem (r : Roster) : (fun p => (rosterUnits r p : K)) ∈ NetF := by
    rcases r with _ | t
    · exact hu₀
    · exact t.val.property
  choose N hN readN using rosterMem
  let a := Fintype.card Roster
  let idx : Fin a ≃ Roster := (Fintype.equivFin Roster).symm
  -- pay the roster networks
  obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family_inv
    (fun j => classPullback L (N (idx j)))
    (fun Pal => ∀ i, Pal.Carries (classPullback L (Rs i)))
    (fun _ _ e h i => e _ (h i))
    (fun j Pal' h' => Pal'.exists_network Rs h'
      (let ⟨V, E, fV, fE, G, plane, W, hW, hval⟩ := (hN (idx j)).1
       ⟨V, E, fV, fE, G, plane, W, hW, 1, by rw [hval, Units.val_one, one_smul]⟩))
    Pal hRs
  choose old hold readOld using h₁
  -- the physical slice
  let Ip := {xy : Fin q × Fin q // S (L.rowClass xy.1) (L.rowClass xy.2)}
  let project : Ip → Is := fun i => ⟨(L.rowClass i.val.1, L.rowClass i.val.2), i.property⟩
  have Nne (r : Roster) (p : Is) : N r p.1.1 p.1.2 ≠ 0 := ((hN r).2 _ _).mpr p.2
  let source (j : Fin a) (i : Ip) : Qbarˣ := Units.mk0 _ (Nne (idx j) (project i))
  have Zne (p : Is) : Z p.1.1 p.1.2 ≠ 0 := by
    intro h0
    have := positive _ _ p.2
    rw [h0, map_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  let target (i : Ip) : Qbarˣ := Units.mk0 _ (Zne (project i))
  -- the relations on the class slice
  let liftQ : Kˣ →* Qbarˣ := Units.map Pal.F.intoQbar.toMonoidHom
  have liftInj : Function.Injective liftQ := Units.map_injective Pal.F.intoQbar.injective
  have classRelations (e : Is → ℤ)
      (equal : ∀ r : Roster, SymPlGH.torusCharacter e (rosterUnits r) = 1) :
      SymPlGH.torusCharacter e (fun p : Is => Units.mk0 _ (Zne p)) = 1 := by
    have finite : ∀ v ∈ G', IsOfFinOrder (SymPlGH.torusCharacter e v) := by
      apply (tests e).mp
      intro t ht
      exact (congrArg IsOfFinOrder (equal (some ⟨t, ht⟩))).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩)
    let liftC : Qbarˣ →* ℂˣ := Units.map SymPlGH.Bridge.qbarComplexEmbedding.toMonoidHom
    have liftCInj : Function.Injective liftC :=
      Units.map_injective SymPlGH.Bridge.qbarComplexEmbedding.injective
    apply liftCInj
    rw [← SymPlGH.torusCharacter_map, map_one]
    exact SymPlGH.torusCharacter_eq_one_of_positiveClosure Pal.F.complexEmbedding NetF e
      (fun v hv => finite v hv) _ (fun p => positive _ _ p.2) (fun p => real _ _ p.2) memberF
  have relations (e : Ip → ℤ) (equal : ∀ j, SymPlGH.torusCharacter e (source j) = 1) :
      SymPlGH.torusCharacter e target = 1 := by
    have ht : target = (fun p : Is => Units.mk0 _ (Zne p)) ∘ project := rfl
    rw [ht, SymPlGH.torusCharacter_comp]
    exact classRelations (fun p => ∑ i ∈ Finset.univ with project i = p, e i) (fun r => by
      apply liftInj
      rw [map_one, ← SymPlGH.torusCharacter_map]
      have hsrc : (fun p => liftQ (rosterUnits r p)) =
          (fun p : Is => Units.mk0 _ (Nne r p)) := by
        funext p
        apply Units.ext
        change Pal.F.intoQbar (rosterUnits r p : K) = N r p.1.1 p.1.2
        exact readN r p
      rw [hsrc]
      have e' := equal (idx.symm r)
      have hs : source (idx.symm r) = (fun p : Is => Units.mk0 _ (Nne r p)) ∘ project := by
        funext i
        apply Units.ext
        simp only [source, Equiv.apply_symm_apply]
        rfl
      rwa [hs, SymPlGH.torusCharacter_comp] at e')
  -- factor the target through characters of the roster and pay it
  obtain ⟨factors, product⟩ :=
    SymPlGH.exists_torusCharacterFactors_of_algebraicClosure source target relations
  obtain ⟨access⟩ := Pal₁.access
  let allowed (x y : Fin Pal₁.dt) := x = Pal₁.tag ∧ y = Pal₁.tag
  obtain ⟨E, embed, result, fieldRead, tableRead, ⟨paid⟩⟩ :=
    TwoSorted.exists_fixedFieldProductSpecializationQuery Pal₁.F Pal₁.M Pal₁.U (fun _ => 1)
      Pal₁.dom Pal₁.B Pal₁.T old (fun j => TwoSorted.zeroExtendedUnitCharacter (factors j))
      allowed (by rintro j x y ⟨rfl, rfl⟩; exact hold j) access
  have one : (fun _ : Fin q => embed (1 : Pal₁.F.K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one embed
  rw [one] at paid
  refine ⟨{ F := E, lift := embed.comp Pal₁.lift,
             lift_qbar := fun x => (fieldRead _).trans (Pal₁.lift_qbar x),
             b := Pal₁.b + 1, u := Pal₁.u, dt := Pal₁.dt,
             M := appendOne (fun i x y => embed (Pal₁.M i x y)) result,
             U := fun i x => embed (Pal₁.U i x), dom := Pal₁.dom,
             B := appendOne Pal₁.B allowed, T := Pal₁.T, tag := Pal₁.tag, full := Pal₁.full,
             access := ⟨paid⟩ }, ext₁.trans ?_, ?_⟩
  · rintro A ⟨m, hm, read⟩
    refine ⟨Fin.castAdd 1 m, ?_, fun x y => ?_⟩
    · simpa only [appendOne_old] using hm
    · have h : appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.castAdd 1 m) =
          fun x y => embed (Pal₁.M m x y) := appendOne_old _ _ _
      show E.intoQbar (appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.castAdd 1 m) x y) = _
      rw [show appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.castAdd 1 m) x y =
        embed (Pal₁.M m x y) from congrFun (congrFun h x) y]
      exact (fieldRead _).trans (read x y)
  · refine ⟨Fin.last Pal₁.b, ?_, fun x y => ?_⟩
    · change appendOne Pal₁.B allowed (Fin.last Pal₁.b) Pal₁.tag Pal₁.tag
      simp only [appendOne_aux, allowed, and_self]
    · have h : appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.last Pal₁.b) = result :=
        appendOne_aux _ _
      show E.intoQbar (appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.last Pal₁.b) x y) = _
      rw [show appendOne (fun i x y => embed (Pal₁.M i x y)) result (Fin.last Pal₁.b) x y =
        result x y from congrFun (congrFun h x) y, tableRead]
      by_cases hS : S (L.rowClass x) (L.rowClass y)
      · let i : Ip := ⟨(x, y), hS⟩
        have read := congrArg (Units.coeHom Qbar) (product i)
        rw [map_prod] at read
        change (Z (L.rowClass x) (L.rowClass y)) = ∏ j, (factors j (source j i) : Qbar) at read
        simp only [classPullback]
        rw [read]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [readOld j x y]
        exact TwoSorted.zeroExtendedUnitCharacter_unit (factors j) (source j i)
      · simp only [classPullback, zero _ _ hS]
        have hj : 0 < a := Fintype.card_pos
        refine Finset.prod_eq_zero (i := ⟨0, hj⟩) (Finset.mem_univ _) ?_
        rw [readOld, show classPullback L (N (idx ⟨0, hj⟩)) x y = 0 from by
          simp only [classPullback]
          by_contra hne
          exact hS (((hN (idx ⟨0, hj⟩)).2 _ _).mp hne)]
        exact map_zero _

/-- **Paying a compatible table**: a class table vanishing where a
carried class table vanishes, with equal products on equal-length
nonvanishing words wherever the carried table has them. -/
theorem exists_compatible (Pal : ClassPalette P) {A B : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hA : Pal.Carries (classPullback L A)) (hzero : ∀ a b, A a b = 0 → B a b = 0)
    (hcompat : Compatible (fun p : Fin L.order × Fin L.order => A p.1 p.2)
      (fun p : Fin L.order × Fin L.order => B p.1 p.2)) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L B) := by
  obtain ⟨Pal₁, ext₁, hc⟩ := Pal.exists_extendConstants
    (Finset.univ.image fun p : Fin L.order × Fin L.order => B p.1 p.2)
  choose k hk using fun a b => hc (B a b) (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
  obtain ⟨l, hl, read⟩ := ext₁ _ hA
  let N : Matrix (Fin q) (Fin q) Pal₁.F.K := fun x y => k (L.rowClass x) (L.rowClass y)
  have hN (x y : Fin q) : Pal₁.F.intoQbar (N x y) = B (L.rowClass x) (L.rowClass y) := hk _ _
  have zero (x y : Fin q) (h0 : Pal₁.M l x y = 0) : N x y = 0 := by
    apply Pal₁.F.intoQbar.injective
    rw [hN, map_zero]
    apply hzero
    have := read x y
    rw [h0, map_zero] at this
    exact this.symm
  have compat : Compatible (fun p : Fin q × Fin q => Pal₁.M l p.1 p.2)
      (fun p : Fin q × Fin q => N p.1 p.2) := by
    intro xs ys hlen hxs hys heq
    let cl : Fin q × Fin q → Fin L.order × Fin L.order :=
      fun p => (L.rowClass p.1, L.rowClass p.2)
    have toQ (zs : List (Fin q × Fin q)) :
        Pal₁.F.intoQbar ((zs.map fun p => Pal₁.M l p.1 p.2).prod) =
          ((zs.map cl).map fun p => A p.1 p.2).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact read p.1 p.2
    have toQN (zs : List (Fin q × Fin q)) :
        Pal₁.F.intoQbar ((zs.map fun p => N p.1 p.2).prod) =
          ((zs.map cl).map fun p => B p.1 p.2).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact hN p.1 p.2
    have nz (zs : List (Fin q × Fin q)) (h : ∀ i ∈ zs, Pal₁.M l i.1 i.2 ≠ 0) :
        ∀ i ∈ zs.map cl, A i.1 i.2 ≠ 0 := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      have := read p.1 p.2
      intro h0
      apply h p hp
      apply Pal₁.F.intoQbar.injective
      rw [this, map_zero]
      exact h0
    apply Pal₁.F.intoQbar.injective
    rw [toQN, toQN]
    apply hcompat _ _ (by simp only [List.length_map, hlen]) (nz xs hxs) (nz ys hys)
    rw [← toQ, ← toQ, heq]
  obtain ⟨Pal₂, ext₂, carries⟩ := Pal₁.exists_appendCompatible l hl N zero
    (hasProductMaps_of_compatible _ _ compat)
  refine ⟨Pal₂, ext₁.trans ext₂, ?_⟩
  have e : classPullback L B = fun x y => Pal₁.F.intoQbar (N x y) := by
    ext x y
    exact (hN x y).symm
  rw [e]
  exact carries

end ClassPalette

/-- **Every adjoinable class matrix is carried** by a palette extending
any palette that carries the edge. -/
theorem ClassAdjoinable.exists_palette {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (h : ClassAdjoinable L R) :
    ∀ Pal : ClassPalette P, Pal.Carries (edgeQbar P) →
      ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L R) := by
  induction h with
  | actual hT c =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := Pal.exists_actual hedge hT
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_smul h₁ c
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩
  | network Rs _ hN ih =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family
      (fun i => classPullback L (Rs i)) ih Pal hedge
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_network Rs h₁ hN
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩
  | physicalNetwork Rs _ hN ih =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family
      (fun i => classPullback L (Rs i)) ih Pal hedge
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_physicalNetwork (ext₁ _ hedge) Rs h₁ hN
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩
  | positiveClosure Rs _ positive real member ih =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family
      (fun i => classPullback L (Rs i)) ih Pal hedge
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_positiveClosure Rs h₁ positive real member
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩
  | supportClosure Rs _ S zero positive real member ih =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family
      (fun i => classPullback L (Rs i)) ih Pal hedge
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_supportClosure Rs h₁ S zero positive real member
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩
  | compatible _ hzero hcompat ih =>
    intro Pal hedge
    obtain ⟨Pal₁, ext₁, h₁⟩ := ih Pal hedge
    obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_compatible h₁ hzero hcompat
    exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩

end SymPlGH.Hardness.Ordinary
