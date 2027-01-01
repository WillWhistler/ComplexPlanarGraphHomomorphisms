module

public import SymPlGH.Problem.ConnectedColumnSectorValue
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Complexity.Structured.Conditional
public import PlanarHom.SourceListRecode

/-!
# All connected inputs to a paid column sector

The query for an edgeful component uses the original row-first
code. An edgeless connected component contributes the appropriate
fixed colour count and issues no query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines SymPlGH.TwoSorted.ColumnCorners
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

abbrev ConnectedColumnSectorQuery.Host := ConnectedHostNonemptyPlaneInput
open ConnectedColumnSectorQuery
abbrev SectorInput := {g : MixedCode // NativeSectorValid BareDegreeGuard g}
abbrev sectorBits :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeSectorValid BareDegreeGuard)

private theorem edgeless_host_count (input : Host) (edgeless : input.val.val.edges = []) :
    input.val.val.leftVertices + input.val.val.rightVertices = 1 := by
  let g := input.val.toOrdinaryInput.val
  have edges : g.edges = [] := by
    change (input.val.val.edges.map _) = []
    rw [edgeless]
    rfl
  let G := g.toGraph (Classical.choose input.val.toOrdinaryInput.property)
  have same {x y : Fin g.vertices} (path : Relation.ReflTransGen G.EdgeStep x y) : x = y := by
    induction path with
    | refl => rfl
    | tail _ step _ =>
        obtain ⟨edge,_⟩ := step
        exact (by simpa [edges] using edge.isLt : False).elim
  have one : g.vertices ≤ 1 := by
    by_contra! many
    have size : 0 < g.vertices := Nat.zero_lt_of_lt many
    have equal := same (input.property.2 ⟨0,size⟩ ⟨1,many⟩)
    exact Nat.zero_ne_one (congrArg Fin.val equal)
  change input.val.val.leftVertices + input.val.val.rightVertices ≤ 1 at one
  have inhabited := input.property.1
  omega

theorem bareValue_edgeless_host {l r : ℕ} (P : Presentation l r)
    (input : Host) (edgeless : input.val.val.edges = []) :
    bareValue P input.val = if 0 < input.val.val.leftVertices then (l : P.field.K) else (r : P.field.K) := by
  have size := edgeless_host_count input edgeless
  let g := input.val.val
  have product (a : Fin g.leftVertices → Fin l) (b : Fin g.rightVertices → Fin r) :
      (∏ e : Fin g.edges.length, P.block
        (a ⟨(g.edges.get e).1, ((Classical.choose input.val.property) e).1⟩)
        (b ⟨(g.edges.get e).2, ((Classical.choose input.val.property) e).2⟩)) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    exact (by simpa [g,edgeless] using e.isLt : False).elim
  change g.leftVertices + g.rightVertices = 1 at size
  change (∑ a : Fin g.leftVertices → Fin l, ∑ b : Fin g.rightVertices → Fin r,
    ∏ e : Fin g.edges.length, P.block
      (a ⟨(g.edges.get e).1, ((Classical.choose input.val.property) e).1⟩)
      (b ⟨(g.edges.get e).2, ((Classical.choose input.val.property) e).2⟩)) =
    if 0 < g.leftVertices then (l : P.field.K) else (r : P.field.K)
  simp only [product, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  by_cases h : 0 < g.leftVertices
  · have left : g.leftVertices = 1 := by omega
    have right : g.rightVertices = 0 := by omega
    simp [left, right]
  · have left : g.leftVertices = 0 := by omega
    have right : g.rightVertices = 1 := by omega
    simp [left, right]

def hostForwardProgram : Program Host MixedCode connectedHostPublicBits encoding.toFinEncoding :=
  forwardCodeProgram.comp (Program.eraseSubtype publicInputBits ConnectedHostNonempty)

def edgefulProgram : Program Host Bool connectedHostPublicBits SymPlGH.boolBitEncoding := by
  let N := BitEncoding.nat
  let E := N.prod (N.prod N)
  let count := MixedCode.fp_edges.comp (PlanarHom.Complexity.ListCodecMachines.fp_length E)
  have live : FP encoding BitEncoding.bool (fun g : MixedCode => decide (0 < g.edges.length)) :=
    ((fp_const encoding N 0).pair count).comp PlanarHom.BinaryArithmetic.fp_comparison
  let bit := live.toLocalProgram SymPlGH.boolBitEncoding (fun _ => rfl)
  exact (bit.comp hostForwardProgram).transport (fun a => decide (0 < a.val.val.edges.length))
    (by
      intro a
      change decide (0 < (a.val.val.toOrdinaryCode.edges.map (fun e => (e.1,e.2,0))).length) = _
      simp [GraphCode.toOrdinaryCode])

def sectorQueriesProgram : Program Host (List SectorInput)
    connectedHostPublicBits (SymPlGH.listBitEncoding sectorBits) := by
  let L := SymPlGH.listBitEncoding encoding.toFinEncoding
  let one := (singletonFramedList encoding.toFinEncoding).comp hostForwardProgram
  let choose := (selectByBool L).comp (edgefulProgram.fanout
    (one.fanout (constant connectedHostPublicBits L ([] : List MixedCode))))
  have legal (a : Host) : ∀ g ∈ choose.run a, NativeSectorValid BareDegreeGuard g := by
    change ∀ g ∈ (if decide (0 < a.val.val.edges.length) then [forwardCode a.val] else []), _
    intro g hit
    by_cases h : 0 < a.val.val.edges.length
    · have eq : g = forwardCode a.val := by simpa [h] using hit
      rw [eq]
      exact nativeSectorValid_forwardCode a h
    · simp [h] at hit
  exact (proofErasedForallListProgram (NativeSectorValid BareDegreeGuard) encoding.toFinEncoding).comp
    (choose.certifyOutput legal)

theorem sectorQueriesProgram_read (input : Host) :
    ((sectorQueriesProgram.run input).map Subtype.val) =
      if 0 < input.val.val.edges.length then [forwardCode input.val] else [] := by
  unfold sectorQueriesProgram
  rw [Program.comp_run, proofErasedForallListProgram_run]
  rw [listSubtypeOfForall_map_val]
  change (if decide (0 < input.val.val.edges.length) then [forwardCode input.val] else []) = _
  split_ifs <;> simp_all

def sectorRecoverProgram {l r : ℕ} (P : Presentation l r) :
    Program (Host × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding connectedHostPublicBits
        (SymPlGH.listBitEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let L := SymPlGH.listBitEncoding F.toFinEncoding
  let I := SymPlGH.prodBitEncoding connectedHostPublicBits L
  let inp := projectFirst connectedHostPublicBits L
  let sum : Program (List P.field.K) P.field.K L F.toFinEncoding :=
    ((PlanarHom.SourceListRecode.fp_recode F).comp (PlanarHom.MaterializedFieldListMachines.fp_sum
      P.field.planarHomBasis)).toLocalProgram F.toFinEncoding (fun _ => rfl)
  let lone := (selectByBool F.toFinEncoding).comp
    ((ConnectedHostNonemptyPlaneInput.leftPositiveProgram.comp inp).fanout
      ((constant I F.toFinEncoding (l : P.field.K)).fanout
        (constant I F.toFinEncoding (r : P.field.K))))
  exact (selectByBool F.toFinEncoding).comp
    ((edgefulProgram.comp inp).fanout ((sum.comp (projectSecond connectedHostPublicBits L)).fanout lone))

set_option backward.isDefEq.respectTransparency false in
/-- The named corner sector has the exact same value as the restricted
connected input. Edgeless inputs are paid locally. -/
def connectedColumnSectorFiniteQuery
    {l r t : ℕ} {W : Type} [Fintype W]
    (P : Presentation l r) (M : Matrix (Fin (l+r)) (Fin (l+r)) P.field.K)
    (block : ∀ x y, M (Fin.castAdd r x) (Fin.natAdd l y) = P.block x y)
    (classOf : Fin r → W) (sector : W)
    (cols : Fin t ≃ {i : Fin r // classOf i = sector}) :
    let Q := restrictPhysicalColumn P classOf sector cols
    let F := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    StructuredFiniteQuery connectedHostPublicBits sectorBits F F
      (fun a : Host => bareValue Q a.val)
      (fun g : SectorInput => columnSectorValue (ambientColumnClass (l := l) classOf) (some sector)
        (forwardBlockMask colourSide M) Fin.elim0 (fun _ => 1) g.val) := by
  dsimp only
  let Q := restrictPhysicalColumn P classOf sector cols
  refine {
    queries := sectorQueriesProgram.run
    recover := fun g answers => (sectorRecoverProgram Q).run (g,answers)
    queryProgram := sectorQueriesProgram
    recoveryProgram := sectorRecoverProgram Q
    queryProgram_run := fun _ => rfl
    recoveryProgram_run := fun _ => rfl
    correct := ?_ }
  intro a
  let target (g : SectorInput) := columnSectorValue (ambientColumnClass (l := l) classOf) (some sector)
    (forwardBlockMask colourSide M) Fin.elim0 (fun _ => 1) g.val
  have reads : (sectorQueriesProgram.run a).map target =
      ((sectorQueriesProgram.run a).map Subtype.val).map
        (fun g => columnSectorValue (ambientColumnClass (l := l) classOf) (some sector)
          (forwardBlockMask colourSide M) Fin.elim0 (fun _ => 1) g) := by
    rw [List.map_map]
    rfl
  change (if decide (0 < a.val.val.edges.length) then ((sectorQueriesProgram.run a).map target).sum
    else if decide (0 < a.val.val.leftVertices) then (l : Q.field.K) else (t : Q.field.K)) = _
  rw [reads,sectorQueriesProgram_read]
  by_cases h : 0 < a.val.val.edges.length
  · simpa only [h, decide_true, ite_true, List.map_singleton, List.sum_singleton] using
      forwardColumnSector_eq_bareValue P M block classOf sector cols a h
  · have empty : a.val.val.edges = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simpa only [h, decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] using
      (bareValue_edgeless_host Q a empty).symm

end SymPlGH.TwoSorted.NativeColumnCoupon
