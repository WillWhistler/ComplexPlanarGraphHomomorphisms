module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns

/-!
# The values of the decorations and of the members of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

The walk on `D⁺` reads every turn slot as the image of the start slot of its label under the value of its member
times the values of its decorations (Lemma 14.47). These values are computed from the record and the text
tuple `y`:

* the decoration at the address `h` has the value `Record.decoValD h` (`b`, the bijection of the decoration of a
  flattened node, `ν_X = b · ν_Y`);
* the member of the word node at the offset `off` (`Record.nodeMember`) is, at a cup or a cap on a flattened node of
  no literal letter, the member `a_o` of the occurrence of the node at the bend; at the other word nodes, which
  read a leaf of their own, the value `extraVal` of the chain from the start of the run of that leaf.

The lists `Record.decoVals` and `Record.memberVals` hold them, address by address and offset by offset; their
permutation parts are the values `vz` and `tv` that the walk reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The member of a word node** of `D⁺` at the text tuple `y`: at a cup or a cap on a node that is no literal letter,
the member of the occurrence of the node at the bend; at the other word nodes the value `extraVal` of the node. -/
def Record.nodeMember (y : List (Fin d))
    (extraVal : ℕ × ℕ × CExpr P.R.signature → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (e : ℕ × ℕ × CExpr P.R.signature) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match e.2.2 with
  | .cup q => if isLitNode (Cat.plusProgram r.program) q.1 then extraVal e
      else Record.memberValD Cat K TL hτ code r y q.1 ⟨e.2.1, 0, 0, q.2⟩
  | .cap q => if isLitNode (Cat.plusProgram r.program) q.1 then extraVal e
      else Record.memberValD Cat K TL hτ code r y q.1 ⟨e.2.1, 0, 0, q.2⟩
  | _ => extraVal e

/-- **The members of the word nodes of `D⁺`**, offset by offset. -/
def Record.memberVals (y : List (Fin d))
    (extraVal : ℕ × ℕ × CExpr P.R.signature → RT.Perms ⋊[actHom hτ.act hτ.mul] G) :
    List (RT.Perms ⋊[actHom hτ.act hτ.mul] G) :=
  (wordNodesFrom (Record.plusD Cat K r) 0 0).map (Record.nodeMember Cat K r TL hτ code y extraVal)

/-- **The values of the decorations of `D⁺`**, address by address of its decorated program. -/
def Record.decoVals (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) :
    List (RT.Perms ⋊[actHom hτ.act hτ.mul] G) :=
  (List.range (Record.plusDecoProgram Cat wl K r).length).map (Record.decoValD Cat K TL hτ code r y startVal)

/-- **The member of the word node at an offset** is read from the list of the members. -/
theorem getD_memberVals (y : List (Fin d))
    (extraVal : ℕ × ℕ × CExpr P.R.signature → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    (Record.memberVals Cat K r TL hτ code y extraVal).getD e.1 1 =
      Record.nodeMember Cat K r TL hτ code y extraVal e := by
  have hoff := offsets_wordNodesFrom (Record.plusD Cat K r) 0 0
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hk' : k < ((wordNodesFrom (Record.plusD Cat K r) 0 0).map Prod.fst).length := by simpa using hk
  have h1 : ((wordNodesFrom (Record.plusD Cat K r) 0 0).map Prod.fst)[k] = k := by
    simp only [hoff, List.getElem_range']
    omega
  rw [List.getElem_map] at h1
  rw [h1]
  unfold Record.memberVals
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

/-- **The value of the decoration at an address** is read from the list of the values. -/
theorem getD_decoVals (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) {h : ℕ}
    (hh : h < (Record.plusDecoProgram Cat wl K r).length) :
    (Record.decoVals Cat wl K r TL hτ code y startVal).getD h 1 =
      Record.decoValD Cat K TL hτ code r y startVal h := by
  unfold Record.decoVals
  rw [List.getD_eq_getElem _ _ (by simpa using hh), List.getElem_map, List.getElem_range]

end SymPlGH.Paper.Section14Record
