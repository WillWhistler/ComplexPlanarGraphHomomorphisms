module

public import SymPlGH.Paper.RealHadamard.PrefixSumsIsingValue

/-!
# Ising prefix sums along the dual-tree schedule: the factor of a component

The factor of a component at the stage of its pins (`componentValue`) is
computed in polynomial time from the raw component, its pins and its site
pairs (`fp_componentValue`). The stage graph is evaluated by the gadget code of
`PinnedIsingFace` (Section 48, pins on one face): the spin of a pinned vertex
is its colour, and the site of a vertex is read from the site pairs
(`faceEval`, a `StageEvaluator` by `stageEvaluator_faceEval`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Paper.Witnesses
open scoped BigOperators

abbrev N_prefixSumsIsingMachines := PlanarHom.Complexity.BitEncoding.nat
abbrev PrefixSumsIsingMachines.Bo := PlanarHom.Complexity.BitEncoding.bool
open PrefixSumsIsingMachines
abbrev U_prefixSumsIsingMachines := PlanarHom.Complexity.BitEncoding.unaryNat
abbrev NN_prefixSumsIsingMachines := N_prefixSumsIsingMachines.prod N_prefixSumsIsingMachines

/-! ### The evaluator of a stage -/

/-- The spin of a colour: `1` for the colour `1`. -/
def spinBit (c : ℕ) : Bool := decide (c = 1)

/-- The site of a vertex read from the site pairs, whatever its degree. -/
def listSite (pairs : List (ℕ × ℕ)) (i _d : ℕ) : Bool := sideAt pairs i

/-- The evaluation of a stage graph by its gadget code: the scalar of the
pins to `1` times the labelled Ising evaluation `Fs` of the gadget code. -/
def faceEval (L : ExactFieldPresentation)
    (Fs : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) → L.K)
    (r : (MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ)) : L.K :=
  faceScale spinBit L.K r.1.2 * Fs (faceGadgetCode spinBit r.1.1 r.1.2,
    (faceLabels spinBit r.1.1 r.1.2, faceSites spinBit (listSite r.2) r.1.1 r.1.2))

theorem pinBits_spinBit (input : PinnedFaceInput 2) (v : Fin input.graph.vertices) :
    input.pinBits spinBit v = natPin input.pinPairs v.val := by
  unfold PinnedFaceInput.pinBits natPin PinnedFaceInput.pinPairs pinOfList
  rw [List.find?_map, Option.map_map, Option.map_map]
  have hc : ((fun p : ℕ × ℕ => decide (p.1 = v.val)) ∘
      fun p : Fin input.graph.vertices × Fin 2 => (p.1.val, p.2.val)) = fun p => decide
          (p.1 = v) := by
    funext p
    simp [Fin.val_inj]
  rw [hc, Option.map_map]
  rfl

/-- The gadget evaluation is an evaluator of pinned Ising sums on one face. -/
theorem stageEvaluator_faceEval (L : ExactFieldPresentation) (κ : L.K)
    (Fs : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) → L.K)
    (hcs : ∀ x : LabelSiteInput 4, Fs x.1 = labelSiteIsingValue ![κ, 0, 2, -1 / 2] x) :
    StageEvaluator κ (faceEval L Fs) := by
  intro input sp
  have : CharZero L.K := Algebra.charZero_of_charZero ℚ L.K
  have hv := input.faceGadget_value spinBit (listSite sp) κ
  have hp : input.pinBits spinBit = fun v => natPin input.pinPairs v.val :=
    funext (pinBits_spinBit input)
  rw [hp] at hv
  refine Eq.trans ?_ hv.symm
  unfold faceEval
  rw [← hcs]
  rfl

/-! ### Machines -/

section Machines

variable (L : ExactFieldPresentation)

/-- Field values in the fixed basis. -/
local notation "KB" => numberFieldEncoding L.planarHomBasis

theorem fp_isingEntry (κ : L.K) : FP NN_prefixSumsIsingMachines KB (fun w => isingEntry κ w.1 w.2) :=
  (FP.ite (PlanarHom.RadialPotts.Numeric.fp_eq (fp_fst N_prefixSumsIsingMachines N_prefixSumsIsingMachines) (fp_snd N_prefixSumsIsingMachines N_prefixSumsIsingMachines)) (fp_const _ KB 1)
    (fp_const _ KB κ)).congr fun w => by simp [isingEntry]

theorem fp_isingDeleted (D : SchedulePrograms) (κ : L.K) :
    FP rawPinsBits KB (fun z => isingDeleted κ z.1 z.2) := by
  have hk := fp_stageReads D
  have hS : FP rawPinsBits N_prefixSumsIsingMachines.list (fun z => stageEdges z.1 (stageReads z.1 z.2)) :=
    (((fp_fst rawComponentBits pinsBits).pair hk).comp (fp_stageData D)).comp (fp_fst _ _)
  let C := NN_prefixSumsIsingMachines.list.prod pinsBits
  have hend : FP (C.prod N_prefixSumsIsingMachines) NN_prefixSumsIsingMachines (fun w => w.1.1.getD w.2 (0, 0)) :=
    (((fp_fst C N_prefixSumsIsingMachines).comp (fp_fst _ _)).pair (fp_snd C N_prefixSumsIsingMachines)).comp
      (PlanarHom.FisherCodeMachines.fp_getD NN_prefixSumsIsingMachines (0, 0))
  have hlp : FP (C.prod N_prefixSumsIsingMachines) pinsBits (fun w => w.1.2) := (fp_fst C N_prefixSumsIsingMachines).comp (fp_snd _ _)
  have hc1 := (hlp.pair (hend.comp (fp_fst _ _))).comp fp_pinColour
  have hc2 := (hlp.pair (hend.comp (fp_snd _ _))).comp fp_pinColour
  have hw := (hc1.pair hc2).comp (fp_isingEntry L κ)
  have hctx : FP rawPinsBits C (fun z => (z.1.2.1, z.2)) :=
    ((fp_fst rawComponentBits pinsBits).comp ((fp_snd _ _).comp (fp_fst _ _))).pair
      (fp_snd rawComponentBits pinsBits)
  have hm := (hctx.pair hS).comp (PlanarHom.ListContextMachines.fp_mapWithContext C N_prefixSumsIsingMachines _ _ hw)
  have hp := ((fp_const rawPinsBits KB 1).pair hm).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  exact hp.congr fun z => by
    simp only [Function.comp_apply, one_mul]
    rfl

theorem fp_stageMixed (D : SchedulePrograms) :
    FP rawPinsBits MixedCode.encoding (fun z => stageMixed z.1 z.2) := by
  have hk := fp_stageReads D
  have hd : FP rawPinsBits stageBits (fun z => stageData z.1 (stageReads z.1 z.2)) :=
    ((fp_fst rawComponentBits pinsBits).pair hk).comp (fp_stageData D)
  have hcode := (hd.comp (fp_snd _ _)).comp ((fp_fst _ _).comp (fp_fst _ _))
  have hV := hcode.comp (fp_fst U_prefixSumsIsingMachines NN_prefixSumsIsingMachines.list)
  have hE := hcode.comp (fp_snd U_prefixSumsIsingMachines NN_prefixSumsIsingMachines.list)
  have hlab : FP NN_prefixSumsIsingMachines (N_prefixSumsIsingMachines.prod NN_prefixSumsIsingMachines) (fun e : ℕ × ℕ => (e.1, (e.2, 0))) :=
    (fp_fst N_prefixSumsIsingMachines N_prefixSumsIsingMachines).pair ((fp_snd N_prefixSumsIsingMachines N_prefixSumsIsingMachines).pair (fp_const NN_prefixSumsIsingMachines N_prefixSumsIsingMachines 0))
  have hold := hE.comp (PlanarHom.ListMapMachines.fp_map NN_prefixSumsIsingMachines (N_prefixSumsIsingMachines.prod NN_prefixSumsIsingMachines) _ hlab)
  have htuple := hV.pair (hold.pair (fp_const rawPinsBits NN_prefixSumsIsingMachines.list []))
  refine htuple.transportOutput fun z => ?_
  rfl

theorem fp_spinBit : FP N_prefixSumsIsingMachines Bo spinBit :=
  (PlanarHom.RadialPotts.Numeric.fp_eq (fp_id N_prefixSumsIsingMachines) (fp_const N_prefixSumsIsingMachines N_prefixSumsIsingMachines 1)).congr fun _ => rfl

theorem fp_listSite : FP (pinPairBits.list.prod (N_prefixSumsIsingMachines.prod U_prefixSumsIsingMachines)) Bo
    (fun p => listSite p.1 p.2.1 p.2.2) :=
  (((fp_fst _ _).pair ((fp_snd _ _).comp (fp_fst N_prefixSumsIsingMachines U_prefixSumsIsingMachines))).comp fp_sideAt).congr fun _ => rfl

theorem fp_faceEval (Fs : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) → L.K)
    (hFs : FP labelSiteRaw KB Fs) : FP rawShore KB (faceEval L Fs) :=
  (fp_faceBit spinBit fp_spinBit listSite fp_listSite L Fs hFs).congr fun _ => rfl

theorem fp_singleValue : FP (pinsBits.prod pinsBits) KB (fun w => singleValue w.1 w.2) := by
  have hnil : FP (pinsBits.prod pinsBits) Bo (fun w => decide (w.2.length = 0)) :=
    PlanarHom.RadialPotts.Numeric.fp_eq
      ((fp_snd pinsBits pinsBits).comp (PlanarHom.Complexity.ListCodecMachines.fp_length NN_prefixSumsIsingMachines))
      (fp_const _ N_prefixSumsIsingMachines 0)
  have hside : FP (pinsBits.prod pinsBits) Bo (fun w => sideAt w.1 0) :=
    ((fp_fst pinsBits pinsBits).pair (fp_const _ N_prefixSumsIsingMachines 0)).comp fp_sideAt
  refine (FP.ite hnil (FP.ite hside (fp_const _ KB 0) (fp_const _ KB 2)) (fp_const _ KB 1)).congr
    fun w => ?_
  by_cases h1 : w.2 = []
  · by_cases h2 : (PlanarHom.PfaffianList.lookup (0, 0) w.1 0).2 = 1
    · simp [singleValue, h1, h2, sideAt]
    · simp [singleValue, h1, h2, sideAt]
  · simp [singleValue, h1]

/-- A component item: the raw component, its pins and its site pairs. -/
abbrev compItemBits : PlanarHom.Complexity.BitEncoding
    (RawComponent × (List (ℕ × ℕ) × List (ℕ × ℕ))) :=
  rawComponentBits.prod (pinsBits.prod pinsBits)

/-- **The factor of a component in polynomial time**, for an evaluator of
stage graphs computed in polynomial time. -/
theorem fp_componentValue (D : SchedulePrograms) (κ : L.K)
    (eval : (MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → L.K) (heval : FP rawShore KB eval) :
    FP compItemBits KB (fun it => componentValue κ eval it.1 it.2.1 it.2.2) := by
  have hx := fp_fst rawComponentBits (pinsBits.prod pinsBits)
  have hlp := (fp_snd rawComponentBits (pinsBits.prod pinsBits)).comp (fp_fst pinsBits pinsBits)
  have hsp := (fp_snd rawComponentBits (pinsBits.prod pinsBits)).comp (fp_snd pinsBits pinsBits)
  have hxl : FP compItemBits rawPinsBits (fun it => (it.1, it.2.1)) := hx.pair hlp
  have hdel := hxl.comp (fp_isingDeleted L D κ)
  have hedge := hxl.comp (fp_stageHasEdge D)
  have hev := (((hxl.comp (fp_stageMixed D)).pair hlp).pair hsp).comp heval
  have hsingle := (hsp.pair hlp).comp (fp_singleValue L)
  refine ((hdel.pair (FP.ite hedge hev hsingle)).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).congr fun it => ?_
  unfold componentValue
  simp only [Function.comp_apply]

end Machines

end SymPlGH.Paper.RealHadamard
