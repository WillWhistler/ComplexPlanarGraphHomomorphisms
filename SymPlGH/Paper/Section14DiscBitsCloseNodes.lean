module

public import SymPlGH.Paper.Section14DiscBitsComp
public import SymPlGH.Paper.Section14DiscBitsClose

/-!
# Marked wires through the nodes that bend or close (Section 14.10, Lemma 14.55)

The parts of a cup, of an identity, of a closing and of a rotation mark the wires as the expansion of the node does
(`nodeBitsIncl_cup`, `nodeBitsIncl_ident`, `nodeBitsIncl_close`, `nodeBitsIncl_rotate`): the cup of a string written
letter by letter is the cup of its node, an identity of its letters the identity of its node, and a closing and a
rotation pair the front of the disc of their content as the cap after the expansion of the content does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
  (envO : ℕ → Option (CExpr P.R.signature)) (i : ℕ)

/-- **The cup of a string written letter by letter** is the cup of its node. -/
theorem bitsIncl_cup_flat {p : ℕ} (hp : p < ws.length) (hX : Cat.Listed (Cat.flatW (ws.word p))) :
    BitsIncl Cat ws (.atom ((plusKinds Cat ws).cup (Cat.flatW (ws.word p)))) (.cup (Cat.flatAddr ws p, false)) := by
  intro bs bt a h
  rw [termBits_atom_of (by simp [plusKinds])] at h
  obtain ⟨rfl, u, hu, rfl, rfl⟩ := bitRel_cupPorts Cat ws portWordAt_emptyAddr _ _ _ _ h
  refine ⟨([].any id || (u ++ u.reverse).any id), bitRel_cup_iff.mpr ⟨rfl, ⟨u, ?_, rfl⟩, rfl⟩, fun ha => ?_⟩
  · rw [hu, show (leafPorts Cat ws (Cat.flatW (ws.word p))).flatMap (portWordAt (Cat.plusProgram ws)) =
      Cat.pws ws (leafPorts Cat ws (Cat.flatW (ws.word p))) from rfl, pws_leafPorts _ hX]
    simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]
  · simp only [List.any_append, List.any_reverse, List.any_nil, Bool.false_or] at ha ⊢
    rw [ha]; rfl

/-- **A cup node.** -/
theorem nodeBitsIncl_cup (p : ℕ) (hp : p < ws.length) (hX : Cat.Listed (Cat.flatW (ws.word p))) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.cup p)) (Cat.nodePlus ws leg' K legs envO i (.cup p)) := by
  have h := bitsIncl_cup_flat hp hX
  refine ⟨fun Δ e => ?_, fun b e => ?_, fun t e => ?_⟩
  · cases e; exact ⟨_, rfl, h⟩
  · cases e; exact ⟨_, rfl, bitsIncl_tensor_nil Cat ws h⟩
  · cases e; exact ⟨_, rfl, h⟩

/-- **An identity node.** -/
theorem nodeBitsIncl_ident (p : ℕ) (hp : p < ws.length) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.ident p))
      (Cat.nodePlus ws leg' K legs envO i (.ident p)) := by
  have h : BitsIncl Cat ws (.ident (Cat.flatW (ws.word p))) (Cat.idPorts ws [(Cat.flatAddr ws p, false)]) :=
    bitsIncl_ident_idPorts Cat ws (by simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW])
  refine ⟨fun Δ e => ?_, fun b e => ?_, fun t e => ?_⟩
  · cases e
  · cases e; exact ⟨_, rfl, bitsIncl_tensor_nil Cat ws h⟩
  · cases e; exact ⟨_, rfl, h⟩

/-- **A closing node.** -/
theorem nodeBitsIncl_close (a n p : ℕ) (hIH : NodeBitsIncl Cat ws (env a) (envO a)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.close a n p))
      (Cat.nodePlus ws leg' K legs envO i (.close a n p)) := by
  simp only [nodeParts]
  cases hda : (env a).disc with
  | none => exact nodeBitsIncl_none Cat ws _
  | some da =>
    obtain ⟨x, hx, hinc⟩ := hIH.1 da hda
    cases hla : legs a with
    | none => exact nodeBitsIncl_none Cat ws _
    | some la =>
      cases hc : splitItems ws n la.2 with
      | none => simp only [Option.bind_some, Option.bind_none, hc]; exact nodeBitsIncl_none Cat ws _
      | some c =>
        cases hd : splitItems ws (2 * (ws.word p).length) c.2 with
        | none => simp only [Option.bind_some, Option.map_none, hc, hd]; exact nodeBitsIncl_none Cat ws _
        | some d =>
          simp only [Option.bind_some, Option.map_some, hc, hd]
          have e : Cat.nodePlus ws leg' K legs envO i (.close a n p) = some (.comp x (.tensor
              (Cat.idPorts ws (Cat.ports ws c.1)) (.tensor (.cap (Cat.flatAddr ws p, true))
                (Cat.idPorts ws (Cat.ports ws d.2))))) := by
            simp [PlusCatalogue.nodePlus, hx, hla, hc, hd]
          rw [e]
          exact nodeBitsIncl_discParts Cat ws (bitsIncl_close Cat ws (pp := ⟨.pairing, .cap (Cat.flatAddr ws p, true),
            Cat.flatW (ws.word p) ++ WordNode.dualWord (Cat.flatW (ws.word p)), []⟩) rfl hinc)

/-- **A rotation node**, its content on the empty string with its rotated letters listed. -/
theorem nodeBitsIncl_rotate (a k : ℕ) (hIH : NodeBitsIncl Cat ws (env a) (envO a))
    (hx0 : ∀ x, envO a = some x → (runSrc (Cat.plusProgram ws) x 0).length = 0)
    (hY : ∀ la c, legs a = some la → splitItems ws k la.2 = some c → Cat.Listed (discLetters Cat ws c.1)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.rotate a k))
      (Cat.nodePlus ws leg' K legs envO i (.rotate a k)) := by
  simp only [nodeParts]
  cases hda : (env a).disc with
  | none => exact nodeBitsIncl_none Cat ws _
  | some da =>
    obtain ⟨x, hx, hinc⟩ := hIH.1 da hda
    cases hla : legs a with
    | none => exact nodeBitsIncl_none Cat ws _
    | some la =>
      cases hc : splitItems ws k la.2 with
      | none => simp only [Option.bind_some, hc]; exact nodeBitsIncl_none Cat ws _
      | some c =>
        simp only [Option.bind_some, hc]
        have e : Cat.nodePlus ws leg' K legs envO i (.rotate a k) = some
            (.comp (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1)))
              (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c.1)))
                  (.tensor x (Cat.idPorts ws (Cat.ports ws c.1))))
                (.tensor (Cat.capPorts ws (Cat.ports ws c.1)) (Cat.idPorts ws (Cat.ports ws c.2 ++ Cat.ports ws c.1))))) := by
          simp [PlusCatalogue.nodePlus, hx, hla, hc]
        rw [e]
        exact nodeBitsIncl_discParts Cat ws (bitsIncl_rotate hinc (hx0 x hx) (hY la c hla hc))

end SymPlGH.Paper.Section14Composite
