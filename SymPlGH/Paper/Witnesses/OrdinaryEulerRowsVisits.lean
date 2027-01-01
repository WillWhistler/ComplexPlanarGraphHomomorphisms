module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerRowsMap
public import SymPlGH.Paper.Witnesses.OrdinaryEulerRowsCentral
public import SymPlGH.Problem.Reverse.ReverseFacePublicVisits

/-!
# The centred rows on the measured visits of the black faces

For rotation rows of a graph code, the black faces of the checkerboard centred at a root dart
are the selected orbits of the face permutation. Each such orbit starts at the least numbered
dart of its face, the root printed by the centred contours program. The printed rows are then
exactly the measured visits of these orbits: the edge of each visit, its arrival vertex, and the
sign of the edge read at the next visit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical Function SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Record
open PlanarHom.MultiGraph
open PlanarHom.FinitePermutationReturnWords PlanarHom.FinitePermutationCycles
open SymPlGH.ProjectingSpider

/-! ### Numbered starts for a face-constant colouring of a numbered map -/

section Numbered

variable {A : Type} [Finite A] (P : Equiv.Perm A) (map : MapCode) (well : map.WellFormed)
    (number : A ≃ Fin map.dartCount)
    (step : ∀ a, number (P a) = (map.facePermutation well) (number a))
    (bit : Fin map.dartCount → Bool)
    (faceStable : ∀ d, bit (map.faceRotation d) = bit d)

local notation "face" => map.facePermutation well
local notation "black" => bit ∘ number
local notation "O" => DisplacedBlackOrbit P black

/-- The least dart of every face of colour `true`. -/
def bitFaceRoots : List (Fin map.dartCount) := (canonicalOrbitSeeds face).filter bit

omit [Finite A] in
include faceStable in
theorem bit_of_sameFace {d e : Fin map.dartCount}
    (same : (map.facePermutation well).SameCycle d e) : bit d = bit e := by
  obtain ⟨i, eq⟩ := same.exists_nat_pow_eq
  subst e
  clear same
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, MapCode.facePermutation_apply]
    exact ih.trans (faceStable _).symm

def bitRoot (o : O) : A :=
  number.symm (permutationOrbitId face (number o.property.choose))

include step in
theorem bitRoot_same (o : O) : P.SameCycle
    (bitRoot P map well number bit o) o.property.choose := by
  apply (sameCycle_iff_of_step P face number step _ _).mpr
  rw [bitRoot, Equiv.apply_symm_apply]
  exact (permutationOrbitId_sameCycle face _).symm

include step faceStable in
/-- Start each selected orbit at the least numbered dart of its face. -/
@[instance_reducible] def bitDisplacedBlackRoots : DisplacedBlackOrbitRoots P black where
  rep := bitRoot P map well number bit
  dark o := (bit_of_sameFace map well bit faceStable
    ((sameCycle_iff_of_step P face number step _ _).mp
        (bitRoot_same P map well number step bit o))).trans
      o.property.choose_spec.1
  atOrbit o := by
    apply Subtype.ext
    refine (Quotient.sound ((sameCycle_displacedCorner_iff P _ _).mpr
      (bitRoot_same P map well number step bit o))).trans ?_
    exact o.property.choose_spec.2

theorem bitRoot_listed (o : O) :
    number ((bitDisplacedBlackRoots P map well number step bit faceStable).rep o) ∈
      bitFaceRoots map well bit := by
  simp only [bitFaceRoots, List.mem_filter, mem_canonicalOrbitSeeds]
  refine ⟨?_, (bitDisplacedBlackRoots P map well number step bit faceStable).dark o⟩
  let d := permutationOrbitId face (number o.property.choose)
  change number (number.symm d) = permutationOrbitId face (number (number.symm d))
  rw [Equiv.apply_symm_apply]
  exact (permutationOrbitId_idempotent face _).symm

omit [Finite A] in
theorem listed_bit (r : Fin (bitFaceRoots map well bit).length) :
    bit ((bitFaceRoots map well bit).get r) = true :=
  (List.mem_filter.mp (List.get_mem _ r)).2

def bitOrbitAtRoot (r : Fin (bitFaceRoots map well bit).length) : O :=
  displacedBlackOrbitAt P black (number.symm ((bitFaceRoots map well bit).get r)) (by
    change bit (number (number.symm _)) = true
    rw [Equiv.apply_symm_apply]
    exact listed_bit map well bit r)

include step faceStable in
/-- The index of each printed root pairs with exactly its selected orbit. -/
def bitDisplacedBlackOrbit : Fin (bitFaceRoots map well bit).length ≃ O := by
  refine Equiv.ofBijective (bitOrbitAtRoot P map well number bit) ⟨?_, ?_⟩
  · intro i j eq
    have onFace : P.SameCycle (number.symm ((bitFaceRoots map well bit).get i))
        (number.symm ((bitFaceRoots map well bit).get j)) :=
      (sameCycle_displacedCorner_iff P _ _).mp (Quotient.exact (congrArg Subtype.val eq))
    have numbered := (sameCycle_iff_of_step P face number step _ _).mp onFace
    simp only [Equiv.apply_symm_apply] at numbered
    have distinct := (canonicalOrbitSeeds_nodup face).filter bit
    apply distinct.get_inj_iff.mp
    have first := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ i)).1
    have last := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ j)).1
    exact first.trans (((permutationOrbitId_eq_iff_sameCycle face _ _).mpr numbered).trans
        last.symm)
  · intro o
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp
        (bitRoot_listed P map well number step bit faceStable o)
    let r : Fin (bitFaceRoots map well bit).length := ⟨i, hi⟩
    refine ⟨r, ?_⟩
    have atRoot : number.symm ((bitFaceRoots map well bit).get r) =
        (bitDisplacedBlackRoots P map well number step bit faceStable).rep o := by
      rw [show (bitFaceRoots map well bit).get r = _ from eq, Equiv.symm_apply_apply]
    have atOrbit := (bitDisplacedBlackRoots P map well number step bit faceStable).atOrbit o
    apply Subtype.ext
    simpa only [bitOrbitAtRoot, displacedBlackOrbitAt, atRoot] using congrArg Subtype.val atOrbit

/-- The measured start is the precise root in that numbered row. -/
theorem bitDisplacedBlackOrbit_atRoot (r : Fin (bitFaceRoots map well bit).length) :
    number ((bitDisplacedBlackRoots P map well number step bit faceStable).rep
      (bitDisplacedBlackOrbit P map well number step bit faceStable r)) =
      (bitFaceRoots map well bit).get r := by
  let o := bitDisplacedBlackOrbit P map well number step bit faceStable r
  let chosen := (bitDisplacedBlackRoots P map well number step bit faceStable).rep o
  have same : P.SameCycle chosen (number.symm ((bitFaceRoots map well bit).get r)) :=
    (sameCycle_displacedCorner_iff P _ _).mp (Quotient.exact (congrArg Subtype.val
      ((bitDisplacedBlackRoots P map well number step bit faceStable).atOrbit o)))
  have numbered := (sameCycle_iff_of_step P face number step _ _).mp same
  simp only [Equiv.apply_symm_apply] at numbered
  have first := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp
    (bitRoot_listed P map well number step bit faceStable o)).1
  have last := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ r)).1
  exact first.trans (((permutationOrbitId_eq_iff_sameCycle face _ _).mpr numbered).trans last.symm)

include step in
private theorem bit_orbit_length (a : A) :
    (MapCode.orbitPortList face (number a)).length = minimalPeriod P a := by
  let row := MapCode.orbitPortList face (number a)
  have iterate : ∀ n, number (P^[n] a) = face^[n] (number a) :=
    fun n => (Semiconj.iterate_right step n a)
  have eq : (orbitPrefix P row.length a).map number = row := by
    dsimp only [row]
    conv_rhs => rw [MapCode.orbitPortList_eq_range_iterate]
    simp only [orbitPrefix, List.map_map, Function.comp_def, iterate]
  have distinct : (orbitPrefix P row.length a).Nodup := by
    apply List.Nodup.of_map (f := number)
    rw [eq]
    exact MapCode.orbitPortList_nodup face (number a)
  exact (period_eq_of_prefix_nodup P a row.length (MapCode.orbitPortList_nonempty face (number a))
    (number.injective ((iterate _).trans (MapCode.orbitPortList_iterate_length face (number a))))
        distinct).symm

/-- The entire printed tour is the measured forward visit word at its numbered start. -/
theorem bitDisplacedBlackOrbit_word (r : Fin (bitFaceRoots map well bit).length)
    (stable : ∀ a, black (P a) = black a) :
    letI := bitDisplacedBlackRoots P map well number step bit faceStable
    let o := bitDisplacedBlackOrbit P map well number step bit faceStable r
    MapCode.orbitPortList face ((bitFaceRoots map well bit).get r) =
      List.ofFn (fun i : Fin (displacedBlackVisitTail P black o+1) =>
        number (displacedBlackVisitRead P black stable ⟨o,i⟩).val) := by
  let inst := bitDisplacedBlackRoots P map well number step bit faceStable
  intro o
  let a := @displacedBlackOrbitRep _ P black inst o
  have first : number a = (bitFaceRoots map well bit).get r :=
    bitDisplacedBlackOrbit_atRoot P map well number step bit faceStable r
  rw [← first]
  have period : (MapCode.orbitPortList face (number a)).length =
      @displacedBlackVisitTail _ P black inst o+1 :=
    (bit_orbit_length P map well number step a).trans
        (@displacedBlackVisitTail_succ _ P black inst _ o).symm
  conv_lhs => rw [MapCode.orbitPortList_eq_range_iterate, period]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (Semiconj.iterate_right step i a).symm

end Numbered

/-! ### The centred checkerboard of rotation rows of a graph code -/

open PlanarCounting.Statement PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open PlanarHom.RadialPotts.Assembly (dartIndexEquiv dartIndexEquiv_val dartIndex)

variable {g : GraphCode} {valid : g.Valid} (R : RotationRows (codeGraph g valid))
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (rowsMap R))).1 = true)
  (c : Dart (Fin g.edges.length))

local notation "P" => R.rotation * reversePerm (Fin g.edges.length)

/-- The computed bit, recoloured by the bit of `c`. -/
abbrev centralBit : Fin (rowsMap R).dartCount → Bool :=
  fun d => computedCheckerboardBit (rowsMap R) d ^^ computedCheckerboardBit (rowsMap R)
      (rowsDartNumber R c)

include success in
theorem centralBit_face (d : Fin (rowsMap R).dartCount) :
    centralBit R c ((rowsMap R).faceRotation d) = centralBit R c d := by
  simp only [centralBit, (computedCheckerboardBit_sound _ success).1]

theorem central_step (a : Dart (Fin g.edges.length)) :
    rowsDartNumber R (P a) = (rowsMap R).facePermutation (rowsMap_wellFormed R)
        (rowsDartNumber R a) :=
  rowsDartNumber_face R (rowsMap_wellFormed R) a

include success in
/-- **The orbit roots of the centred black faces**: each black face of the checkerboard
centred at `c` starts at its least numbered dart. -/
@[instance_reducible] def centralDisplacedBlackRoots : DisplacedBlackOrbitRoots P
    (centralBlack R c) :=
  bitDisplacedBlackRoots P (rowsMap R) (rowsMap_wellFormed R) (rowsDartNumber R) (central_step R)
    (centralBit R c) (centralBit_face R success c)

include success in
/-- The printed roots of the centred black faces are its selected face orbits. -/
def centralDisplacedBlackOrbit :
    Fin (centralRoots (rowsMap R) (rowsMap_wellFormed R)
      (computedCheckerboardBit (rowsMap R) (rowsDartNumber R c))).length ≃
      DisplacedBlackOrbit P (centralBlack R c) :=
  bitDisplacedBlackOrbit P (rowsMap R) (rowsMap_wellFormed R) (rowsDartNumber R) (central_step R)
    (centralBit R c) (centralBit_face R success c)

/-- Each edge has exactly one dart on a black face of the centred checkerboard: the visits of
the black faces are numbered by the edges. -/
def centralVisitEdgeEquiv :
    letI := centralDisplacedBlackRoots R success c
    DisplacedBlackVisit P (centralBlack R c) ≃ Fin g.edges.length :=
  let _ := centralDisplacedBlackRoots R success c
  (displacedBlackVisitEquiv P (centralBlack R c) (centralBlack_face R success c)).trans
    (reverseBlackEdgeEquiv (centralBlack R c) (centralBlack_reverse R success c))

private theorem number_half (d : Dart (Fin g.edges.length)) : (rowsDartNumber R d).val / 2 =
    d.1.val := by
  rw [rowsDartNumber_val]
  rcases d with ⟨e, b⟩
  cases b <;> simp
  omega

private theorem number_parity (d : Dart (Fin g.edges.length)) :
    ((rowsDartNumber R d).val % 2 = 1) ↔ d.2 = true := by
  rw [rowsDartNumber_val]
  rcases d with ⟨e, b⟩
  cases b <;> simp

private theorem visit_atDart (signs : List Bool) (d : Dart (Fin g.edges.length)) :
    reverseFaceVisitAt g.edges signs (numericSuccessorTable (rowsMap R).faceRotation)
        (rowsDartNumber R d).val =
      (d.1.val, ((codeGraph g valid).dartPair ((reversePerm _) d)).1.val,
        signs[(P d).1.val]?.getD false) := by
  have step := rowsDartNumber_faceRotation R d
  have fits : d.1.val < g.edges.length := d.1.isLt
  simp only [reverseFaceVisitAt, number_half, numericSuccessorTable_getD, step,
    number_parity, List.getElem?_eq_getElem fits, Option.getD_some]
  rcases d with ⟨e, b⟩
  cases b <;> simp [reversePerm, PlanarHom.MultiGraph.dartPair, codeGraph, GraphCode.toGraph]

set_option maxHeartbeats 400000 in
/-- **The centred rows on the measured visits.** On the rows of a graph code with a successful
checkerboard, the centred rows program prints, for every black face of the checkerboard centred
at `c` in the order of its roots, the measured visits of that face: the edge of each visit, its
arrival vertex, and the sign of the edge at the next visit. -/
theorem centralRowsProgram_atVisits (signs : List Bool) :
    letI := centralDisplacedBlackRoots R success c
    let stable := centralBlack_face R success c
    let orbit := centralDisplacedBlackOrbit R success c
    let k := displacedBlackVisitTail P (centralBlack R c)
    let visit := displacedBlackVisitRead P (centralBlack R c) stable
    let arrive := reverseBlackFaceArrival (R := R) (centralBlack R c) stable
    let signed := reverseBlackFaceSign R (centralBlack R c) stable
        (fun e => signs[e.val]?.getD false)
    centralRowsProgram.run (g.vertices, ((g.edges, signs), numericCheckerboardTables (rowsMap R)),
        (rowsDartNumber R c).val) =
      ((g.vertices, g.edges.length), List.ofFn (fun f =>
        List.ofFn (fun i : Fin (k (orbit f)+1) =>
          ((visit ⟨orbit f,i⟩).val.1.val, (arrive ⟨orbit f,i⟩).val, signed (orbit f) i)))) := by
  let _ := centralDisplacedBlackRoots R success c
  intro stable orbit k visit arrive signed
  rw [centralRowsProgram_atMap _ _ _ _ (rowsMap_wellFormed R) (rowsDartNumber R c)]
  congr 1
  conv_lhs => rw [← List.ofFn_get (centralRoots _ _ _), List.map_ofFn]
  apply congrArg List.ofFn
  funext f
  simp only [Function.comp_apply]
  change List.map _ (MapCode.orbitPortList _
    ((bitFaceRoots (rowsMap R) (rowsMap_wellFormed R) (centralBit R c)).get f)) = _
  rw [bitDisplacedBlackOrbit_word P (rowsMap R) (rowsMap_wellFormed R) (rowsDartNumber R)
      (central_step R)
    (centralBit R c) (centralBit_face R success c) f stable, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have changeSign : signed (orbit f) i = signs[(P (visit ⟨orbit f,i⟩).val).1.val]?.getD false := by
    change signs[(visit ⟨orbit f, reverseFaceAdvance i⟩).val.1.val]?.getD false = _
    exact congrArg (fun x : Dart (Fin g.edges.length) => signs[x.1.val]?.getD false)
      (displacedBlackVisitRead_advance R (centralBlack R c) stable (orbit f) i)
  change reverseFaceVisitAt g.edges signs (numericSuccessorTable (rowsMap R).faceRotation)
    (rowsDartNumber R (visit ⟨orbit f,i⟩).val).val = _
  rw [visit_atDart R signs, changeSign]
  rfl

end SymPlGH.Paper.Witnesses

end
