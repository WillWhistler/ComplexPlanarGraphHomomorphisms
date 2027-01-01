module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPlus
public import SymPlGH.Paper.Section14RecordMoveShadedSpot

/-!
# A record where the shaded bigon applies, from the facts of the run (Lemma 14.9(a), proof of Lemma 14.23)

The facts at a record of the run where the shaded bigon applies (`SbFacts`) give the unmarked state with its black
bigon and the place of the marks (`SbAt`), without the input of the run: `sbAt_of_sbFacts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A record of the run where the shaded bigon applies describes an unmarked state with a black bigon**, with a
place for the marks, from the facts at the record. -/
theorem sbAt_of_sbFacts {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {nm : Naming} {st : OState Dt}
    {d : ℕ} (hf : SbFacts Kt K letters decs PM r nm st) (hA : Applies r .shadedBigon d) :
    ∃ (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c e₀ : Dt), SbAt Kt K letters decs PM r d nm e st ds c e₀ := by
  obtain ⟨hden, hu, hcl, hrun, hfs, hon⟩ := hf
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hbig, hcol, hsh, he₀⟩ := bbAt_of_applies hde hu hA
  have hd' := hde
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, -, ⟨ds, hp, -⟩, -⟩, -⟩ := hd'
  obtain ⟨c, spot⟩ := exists_spot hu hp
  obtain ⟨hRR, hFlt⟩ := sb_RR_of_denotes hde
  have hdc : d < r.graph.count := hA.1
  have hFd : r.graph.F d < r.graph.count := hFlt d hdc
  have h₁ : r.graph.sbE₁ d < r.graph.count := by
    unfold DartCode.sbE₁; split
    · exact hFd
    · exact hdc
  have h₂ : r.graph.sbE₂ d < r.graph.count := hFlt _ h₁
  exact ⟨e, ds, c, x₀,
    { den := hde, uinv := hu, clean := hcl, run := hrun, forms := hfs, on := hon, stage := hrun.stageInv hon,
      pieces := hp, spot := spot, bigon := hbig, black := hcol, shore := hsh, dart := he₀,
      shape := sbShape_of_denotes hde hu hrun hA, faceShape := sbFaceShape_of_denotes hde hu hrun hA,
      lt := hdc, F_lt := hFd, RR := hRR, R₁ := (hRR _ h₁).2, R₂ := (hRR _ h₂).2 }⟩

end SymPlGH.Paper.Section14Record
