module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerAssemblyValue

/-!
# The scalars of the Eulerian replacement in polynomial time

The list scalars of `OrdinaryEulerAssemblyRaw` are computed in polynomial time from the plain
data, in the fixed basis of an exact field, when the powers of the phases and of `√n` are read
from finite tables:

* `fp_colourN`: the prescribed colour at a vertex;
* `fp_factorProd`: the product of the vertex factors over the left vertices of the sorted query;
* `fp_pathProd`: the product of the entries of the edges after a given number;
* `fp_freeOdd`: the test for a free vertex of odd degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.ProjectingSpider
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.RadialPotts.Numeric (fp_add fp_mul fp_mod fp_lt fp_eq)

local notation "Bits" => PlanarHom.Complexity.BitEncoding

abbrev N_ordinaryEulerAssemblyFP := BitEncoding.nat
abbrev B_ordinaryEulerAssemblyFP := BitEncoding.bool
abbrev OrdinaryEulerAssemblyFP.NP := N_ordinaryEulerAssemblyFP.prod N_ordinaryEulerAssemblyFP
open OrdinaryEulerAssemblyFP
abbrev OrdinaryEulerAssemblyFP.CB := ((N_ordinaryEulerAssemblyFP.prod N_ordinaryEulerAssemblyFP.list).prod NP.list).prod NP.list
abbrev CX := CB.prod NP.list
private abbrev FCtx := (((ℕ × List ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)

namespace EulerRaw

/-! ### Colours -/

theorem colourN_eq_filter (pins : List (ℕ × ℕ)) (v : ℕ) :
    colourN pins v = ((pins.filter fun p => decide (p.1 = v)).map Prod.snd).getD 0 0 := by
  unfold colourN
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = v
    · simp [h]
    · simp only [List.find?_cons, h, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem fp_colourN : FP (NP.list.prod N_ordinaryEulerAssemblyFP) N_ordinaryEulerAssemblyFP (fun p => colourN p.1 p.2) := by
  have hp : FP (N_ordinaryEulerAssemblyFP.prod NP) B_ordinaryEulerAssemblyFP (fun c : ℕ × (ℕ × ℕ) => decide (c.2.1 = c.1)) :=
    fp_eq ((fp_snd N_ordinaryEulerAssemblyFP NP).comp (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP)) (fp_fst N_ordinaryEulerAssemblyFP NP)
  have hf := ((fp_snd NP.list N_ordinaryEulerAssemblyFP).pair (fp_fst NP.list N_ordinaryEulerAssemblyFP)).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_ordinaryEulerAssemblyFP NP _ hp)
  have hm := hf.comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP))
  refine (PathsData.fp_getD N_ordinaryEulerAssemblyFP 0 hm (fp_const _ N_ordinaryEulerAssemblyFP 0)).congr fun p => ?_
  rw [colourN_eq_filter]
  rfl

/-! ### Table lookups -/

variable {Ek : Type} [Field Ek] [Algebra ℚ Ek] {d : ℕ} (bE : Module.Basis (Fin d) ℚ Ek)

theorem fp_lookup (tbl : List Ek) {α : Type} {e : Bits α} {i : α → ℕ} (hi : FP e N_ordinaryEulerAssemblyFP i) :
    FP e (numberFieldEncoding bE) (fun a => tbl.getD (i a) 0) :=
  PathsData.fp_getD _ 0 (fp_const _ _ tbl) hi

/-! ### The vertex factors -/

/-- The vertex factor read from the context: the vertex count, the pinned vertices, the old
edges, the edges of the sorted query and the pins. -/
def factorCtx (phaseTbl sqTbl : List Ek) (rs : Ek) (Lp T₂ : ℕ)
    (c : ((((ℕ × List ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ))) (v : ℕ) : Ek :=
  if v < c.1.1.1.1 then
    if c.1.1.1.2.contains v then
      phaseTbl.getD (colourN c.2 v * Lp +
        (2 * (c.1.2.filter fun e => decide (e.1 = v)).length +
          (Lp - 1) * ((c.1.1.2.filter fun e => decide (e.1 = v)).length +
            (c.1.1.2.filter fun e => decide (e.2 = v)).length)) % Lp) 0
    else sqTbl.getD (QueryRaw.leafCountAt T₂ c.1 v) 0
  else rs * sqTbl.getD (QueryRaw.leafCountAt T₂ c.1 v) 0

theorem fp_factorCtx (phaseTbl sqTbl : List Ek) (rs : Ek) (Lp T₂ : ℕ) :
    FP (CX.prod N_ordinaryEulerAssemblyFP) (numberFieldEncoding bE) (fun p => factorCtx phaseTbl sqTbl rs Lp T₂ p.1
        p.2) := by
  have hc := (fp_fst CX N_ordinaryEulerAssemblyFP).comp (fp_fst CB NP.list)
  have hpins := (fp_fst CX N_ordinaryEulerAssemblyFP).comp (fp_snd CB NP.list)
  have hv := fp_snd CX N_ordinaryEulerAssemblyFP
  have hn := hc.comp ((fp_fst _ _).comp ((fp_fst _ _).comp (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP.list)))
  have hpf := hc.comp ((fp_fst _ _).comp ((fp_fst _ _).comp (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP.list)))
  have hge := hc.comp ((fp_fst _ _).comp (fp_snd _ _))
  have hse := hc.comp (fp_snd _ _)
  have hld := QueryRaw.fp_countEnds Prod.fst (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP) hse hv
  have hd1 := QueryRaw.fp_countEnds Prod.fst (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP) hge hv
  have hd2 := QueryRaw.fp_countEnds Prod.snd (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP) hge hv
  have hcol := (hpins.pair hv).comp fp_colourN
  have hk := fp_mod (fp_add (fp_mul (fp_const _ N_ordinaryEulerAssemblyFP 2) hld)
      (fp_mul (fp_const _ N_ordinaryEulerAssemblyFP (Lp - 1)) (fp_add hd1 hd2)))
    (fp_const _ N_ordinaryEulerAssemblyFP Lp)
  have hidx := fp_add (fp_mul hcol (fp_const _ N_ordinaryEulerAssemblyFP Lp)) hk
  have hpin := fp_lookup bE phaseTbl hidx
  have hlc := (hc.pair hv).comp (QueryRaw.fp_leafCountAt T₂)
  have hsq := fp_lookup bE sqTbl hlc
  have hnew := ((fp_const _ _ rs).pair hsq).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication bE)
  have hcont := (hpf.pair hv).comp PathsData.fp_natContains
  have hold := FP.ite (p := fun p : FCtx × ℕ => p.1.1.1.1.2.contains p.2 = true)
    (hcont.congr fun _ => by simp) hpin hsq
  have hall := FP.ite (p := fun p : FCtx × ℕ => p.2 < p.1.1.1.1.1) (fp_lt hv hn) hold hnew
  exact hall.congr fun p => rfl

/-- The context of the vertex factors. -/
def factorContext (period : ℕ) (r : PathsData) :
    ((((ℕ × List ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)) :=
  (QueryRaw.leafContext period r, r.2)

omit [Algebra ℚ Ek] in
theorem factorCtx_eq (phaseTbl sqTbl : List Ek) (rs : Ek) (Lp period T₂ : ℕ) (r : PathsData) (v : ℕ)
    (hv : v < (QueryRaw.sorted period r).leftVertices) :
    factorCtx phaseTbl sqTbl rs Lp T₂ (factorContext period r) v =
      factorAt (fun y k => phaseTbl.getD (y * Lp + k % Lp) 0)
          (fun k => sqTbl.getD k 0) rs Lp period T₂ r v := by
  have hlc := QueryRaw.leafCountAt_eq period T₂ r v hv
  unfold factorCtx factorAt factorContext
  simp only [QueryRaw.leafContext] at hlc ⊢
  rw [hlc]
  unfold QueryRaw.leftDegreeN QueryRaw.degreeN
  simp only [hv, ↓reduceIte]
  rfl

theorem fp_factorProd (phaseTbl sqTbl : List Ek) (rs : Ek) (Lp period T₂ : ℕ) :
    FP pathsDataBits (numberFieldEncoding bE)
      (factorProd (fun y k => phaseTbl.getD (y * Lp + k % Lp) 0)
          (fun k => sqTbl.getD k 0) rs Lp period T₂) := by
  have hctx : FP pathsDataBits CX (factorContext period) :=
    (QueryRaw.fp_leafContext period).pair QueryRaw.fp_pins
  have hrange := (QueryRaw.fp_leftCount period).comp PlanarHom.UnaryRangeMachines.fp_range
  have hm := (hctx.pair hrange).comp (PlanarHom.ListContextMachines.fp_mapWithContext CX N_ordinaryEulerAssemblyFP
    (numberFieldEncoding bE) _ (fp_factorCtx bE phaseTbl sqTbl rs Lp T₂))
  refine (hm.comp (PlanarHom.MaterializedFieldListMachines.fp_product bE)).congr fun r => ?_
  unfold factorProd
  simp only [Function.comp_apply]
  rw [List.map_reverse, List.prod_reverse]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro v hv
  exact factorCtx_eq phaseTbl sqTbl rs Lp period T₂ r v (List.mem_range.mp hv)

/-! ### The new edges -/

/-- The entry of an edge at the prescribed colours, read from a table of `q × q` entries. -/
def edgeEntry (tbl : List Ek) (q : ℕ) (pe : List (ℕ × ℕ) × (ℕ × ℕ)) : Ek :=
  tbl.getD (colourN pe.1 pe.2.1 * q + colourN pe.1 pe.2.2) 0

theorem fp_edgeEntry (tbl : List Ek) (q : ℕ) :
    FP (NP.list.prod NP) (numberFieldEncoding bE) (edgeEntry tbl q) := by
  have h1 := ((fp_fst NP.list NP).pair ((fp_snd NP.list NP).comp (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP))).comp fp_colourN
  have h2 := ((fp_fst NP.list NP).pair ((fp_snd NP.list NP).comp (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP))).comp fp_colourN
  exact fp_lookup bE tbl (fp_add (fp_mul h1 (fp_const _ N_ordinaryEulerAssemblyFP q)) h2)

theorem fp_pathProd (tbl : List Ek) (q : ℕ) :
    FP (pathsDataBits.prod pathsDataBits) (numberFieldEncoding bE)
      (fun p => pathProd (fun a b => tbl.getD (a * q + b) 0)
          (QueryRaw.graphOf p.1).edges.length p.2) := by
  have hm : FP (pathsDataBits.prod pathsDataBits) N_ordinaryEulerAssemblyFP
      (fun p => (QueryRaw.graphOf p.1).edges.length) :=
    ((fp_fst _ _).comp QueryRaw.fp_graphEdges).comp
        (PlanarHom.Complexity.ListCodecMachines.fp_length NP)
  have he := (fp_snd pathsDataBits pathsDataBits).comp QueryRaw.fp_graphEdges
  have hd := (hm.pair he).comp (PlanarHom.ListDropMachines.fp_drop NP (0, 0))
  have hpins := (fp_snd pathsDataBits pathsDataBits).comp QueryRaw.fp_pins
  have hmap := (hpins.pair hd).comp (PlanarHom.ListContextMachines.fp_mapWithContext NP.list NP
    (numberFieldEncoding bE) _ (fp_edgeEntry bE tbl q))
  exact (hmap.comp (PlanarHom.MaterializedFieldListMachines.fp_product bE)).congr fun p => rfl

/-! ### The test for a free vertex of odd degree -/

/-- Some vertex outside the pins has odd degree, read from the plain data. -/
def freeOdd (r : PathsData) : Bool :=
  decide (0 < ((List.range (QueryRaw.graphOf r).vertices).reverse.filter fun v =>
    !((r.2.map Prod.fst).contains v) &&
      decide ((((QueryRaw.graphOf r).edges.filter fun e => decide (e.1 = v)).length +
        ((QueryRaw.graphOf r).edges.filter fun e => decide (e.2 = v)).length) % 2 = 1)).length)

theorem fp_freeOdd : FP pathsDataBits B_ordinaryEulerAssemblyFP freeOdd := by
  let C0 := (N_ordinaryEulerAssemblyFP.prod N_ordinaryEulerAssemblyFP.list).prod NP.list
  have hctx : FP pathsDataBits C0 (fun r => (QueryRaw.leafContext 0 r).1) :=
    (QueryRaw.fp_leafContext 0).comp (fp_fst _ _)
  have hrange := QueryRaw.fp_graphVertices.comp PlanarHom.UnaryRangeMachines.fp_range
  have hc := fp_fst C0 N_ordinaryEulerAssemblyFP
  have hv := fp_snd C0 N_ordinaryEulerAssemblyFP
  have hpf := hc.comp ((fp_fst _ _).comp (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP.list))
  have hge := hc.comp (fp_snd _ _)
  have hd1 := QueryRaw.fp_countEnds Prod.fst (fp_fst N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP) hge hv
  have hd2 := QueryRaw.fp_countEnds Prod.snd (fp_snd N_ordinaryEulerAssemblyFP N_ordinaryEulerAssemblyFP) hge hv
  have hodd := fp_eq (fp_mod (fp_add hd1 hd2) (fp_const _ N_ordinaryEulerAssemblyFP 2)) (fp_const _ N_ordinaryEulerAssemblyFP 1)
  have hcont := (hpf.pair hv).comp PathsData.fp_natContains
  have hp := PathsData.fp_and (PathsData.fp_not hcont) hodd
  have hf := (hctx.pair hrange).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext C0 N_ordinaryEulerAssemblyFP _ hp)
  have hl := hf.comp (PlanarHom.Complexity.ListCodecMachines.fp_length N_ordinaryEulerAssemblyFP)
  exact (fp_lt (fp_const _ N_ordinaryEulerAssemblyFP 0) hl).congr fun r => rfl

end EulerRaw

end SymPlGH.Paper.Witnesses
