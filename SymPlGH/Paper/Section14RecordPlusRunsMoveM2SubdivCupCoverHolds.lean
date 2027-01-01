module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCupCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPieces

/-!
# The subdivision of the contraction with pieces as a subdivision by cups, with its ports (Lemma 14.8)

The chain data of the subdivision with pieces (`m2RotView_cupChain`), the ports of the top of the chain of cups
(`m2Subdiv_portsTop`) and the covers of the faces away from the face of `ra` (`m2Subdiv_coverOld`) give the
description of the subdivision needed for the cover of its faces (`m2CupCover_holds`), and so the subdivision keeps the
cover of the faces (`m2SubdivCover_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The subdivision with pieces is a subdivision by cups and a crossing with the ports of its faces.** -/
theorem m2CupCover_holds : M2CupCover Cat Kt K letters decs PM ops := by
  intro Dt _ _ st r nm d facts hF hCat hNew hK hWL hOW r₁ hcore hC₁ hC hCI hCW hP hc rs hs hps
  have facts' := facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  have hIv := m2RotView_runInvCore ops hC
  have Fv : M2RelabFacts (r.m2RotView ops d) d :=
    (m2RotView_sameShape ops r d).m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hB' : Backward rs.program := by rw [m2Subdiv_program_core hs hcore]; exact hC₁.backward
  obtain ⟨fa, fW, u, hfa, tgt, s, hraIn, hlegs, hsplit, H, C, -, hlenA⟩ :=
    m2RotView_cupChain (Cat := Cat) ops facts hC hK hF hCat hNew (hWL _) (hOW _) hcore hC₁ hP.covered hCI hCW hc hs hps
  have hraNot : ∀ g (hg : g < (r.m2RotView ops d).faces.length), g ≠ fa →
      (r.m2RotView ops d).m2Ra d ∉ ((r.m2RotView ops d).faces[g]).1 :=
    fun g hg hne h => hne (face_idx_unique hIv.facesNodup.1 hg hfa h hraIn)
  exact ⟨fa, fW, u, _, _, _, _, _, _, _, _, _, _, H, C,
    m2Subdiv_portsTop hs hIv hcore hC₁ hK hps hfa hraIn hlegs hsplit, hlenA,
    m2Subdiv_coverOld hs hF hCat hK hIv hB' Fv hc hraNot⟩

/-- **The subdivision keeps the cover of the faces** (Lemma 14.8 with Lemma 14.23). -/
theorem m2SubdivCover_holds : M2SubdivCover Cat Kt K letters decs PM ops :=
  m2SubdivCover_of Cat Kt K letters decs PM ops (m2CupCover_holds Cat Kt K letters decs PM ops)

end SymPlGH.Paper.Section14Record
