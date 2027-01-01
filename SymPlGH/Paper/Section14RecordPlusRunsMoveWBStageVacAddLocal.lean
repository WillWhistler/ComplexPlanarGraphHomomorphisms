module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddForm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAddForm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossTensor

/-!
# The two contents of the addition of the vacuum step (Theorem 14.10, Lemma 14.40)

The runs of a stored form are runs of its two expressions (`FormRunsX.mapRunsX_add`). The new content
`B ; (T ; (J ⊗ I))` of the disk, the map `J` of its stored form placed after the head and the identity `I` of one
letter, corresponds to the old content (`localAdd_disk`); the new content of the face beyond is the old one beside the
base vector of `N`, a box of one target letter (`localAdd_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of a stored form are runs of its two expressions.** -/
theorem FormRunsX.mapRunsX_add {r : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (h : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) :
    MapRunsX (Cat.plusProgram r.program) Em Ec back fwd NewM NewC (Record.legsAgree Cat K r) where
  newClosedM := h.newClosedM
  newClosedC := h.newClosedC
  newSrc := fun x b hx => h.newSrc x ⟨b, hx⟩
  newTgtM := h.newTgtM
  newTgtC := h.newTgtC
  letter := h.letter
  join := fun a b hab hn => by obtain ⟨φ, hj⟩ := hab; exact h.join a b φ hj hn
  join' := fun a b hab hn => by obtain ⟨φ, hj⟩ := hab; exact h.join' a b φ hj hn
  bf := h.bf
  tgt := h.tgt
  tgtFwd := h.tgtFwd
  marker := fun e he hn => by
    obtain ⟨e₀, he₀, hb, hf, hl, hs, ha⟩ := h.marker e he hn
    exact ⟨e₀, he₀, hb, hf, hs.symm, ha.symm, hl.symm⟩
  marker' := h.marker'

/-- **The new content of the disk corresponds to the old one.** -/
theorem localAdd_disk {W : WordProgram} {B T J I C : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {NewM NewC : ℕ × ℕ → Prop} {CE : ℕ → ℕ → Prop} (hM : MapRunsX W J C back fwd NewM NewC CE) {u : ℕ × ℕ}
    {bu : Bool} (hI : runTgt W I (leafCount (.comp B T : CExpr P.R.signature) + leafCount J) = [(u, bu)]) :
    LocalAdd W C (.comp B (.comp T (.tensor J I))) (fun x => back (unshiftL (leafCount (.comp B T : CExpr P.R.signature)) x))
      (fun y => shiftL (leafCount (.comp B T : CExpr P.R.signature)) (fwd y)) (newMid (.comp B T) J NewM) NewC u CE :=
  LocalAdd.assoc (localAdd_mapComp hM hI)

end SymPlGH.Paper.Section14Record
