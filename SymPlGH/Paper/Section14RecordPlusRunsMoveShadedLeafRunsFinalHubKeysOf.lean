module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubKeys

/-!
# The final digon: the keys around the box of the hub are distinct (proof of Lemma 14.23)

At the records of the run in the final digon with the leaf on the shore `R`, the keys of the closed tree of the hub,
of the trees with it as one tree and of the trees after the first retirement are distinct (`sl_hub_keys_facts`), so
`SLHubKeys` holds (`slHubKeys_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

/-- **The keys around the box of the hub are distinct** (see the head of the file). -/
theorem slHubKeys_of : SLHubKeys D Cat K Kt letters decs PM ops test scale :=
  fun x r r' d N _ hH ha _ _ _ _ _ _ hside _ _ => sl_hub_keys_facts ops scale x r r' d N hH ha hside

end SymPlGH.Paper.Section14Record
