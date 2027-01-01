module

public import SymPlGH.Paper.Section14RecordMoveWLPBigonAlign
public import SymPlGH.Paper.Section14RecordMoveWLPBigonRead

/-!
# The bigon of the unshaded doubled leaf is read from the near side of `U` (Lemma 14.11, Lemma 14.20(a))

When the record describes the stripped state of the leaf, its bigon is read from the near side of the string `U` of
the hub (`bigonRead_of_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Denotes

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  {pl : LeafPlan Dt}

/-- **The bigon is read from the near side of `U`** when the record describes the stripped state of the leaf. -/
theorem bigonRead_of_denotes (inv : StateInv Kt letters decs PM c) (dat : LeafData Kt decs c pl) {K : RecordKit}
    {lr : List ℕ} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K lr r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) : BigonRead K r (e pl.d).val :=
  ⟨wlp_bigon_legs inv dat e hD hI hT hs hFU hdout, wlp_bigon_nodes inv dat e hD hI hT hs hFU hdout⟩

end Denotes

end SymPlGH.Paper.Section14Record
