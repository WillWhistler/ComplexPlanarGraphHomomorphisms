module

public import SymPlGH.Even.Direct.DenRailOff
public import SymPlGH.Even.Direct.Route.RouteEnvTables

/-!
# The split merged table of an entry read at its group words

Lemmas 14.22, 14.36 and 14.37: the oracle of the walk of an entry reads the merged table of its turn
slots split by the kinds of its word nodes, its members at the values of the extended group words. At every key this
is the merged value of the key over the compressed program, its pieces moved through the address map, its members
at the values of the shared group words, split by the kind of the key (`tableOracle_normTurns_routeMerged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Family

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

omit [Fintype H] in
/-- **The split merged table of an entry at a key, its members at the values of the extended group words**, is the
merged value of the key over the compressed program at the values of the shared group words, its pieces moved
through the address map, split by the kind of the key (Lemmas 14.22, 14.36 and 14.37). -/
theorem tableOracle_normTurns_routeMerged (S : SharedPositions R₀) (Pc : DecoProgram) (tab : List (ℕ × ℕ))
    (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀))) (len : ℕ → ℕ) (kinds : List ℕ)
    (leaf : ℕ → RT.Perms × H) (h0 : S.words[0]? = some .one) (k : ℕ) :
    tableOracle (normTurns len kinds (routeMerged S Pc tab rail S.turns origs).1)
        (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left) k =
      (normAt len (kinds.getD k 0) (mergedOracle (compactProg S Pc) (pairValue hτ.act hτ.mul S.words leaf) rail
        (S.turns.map fun t => (t.1, t.2.shiftRefs Pc.length))
        (fun o => ((origs.lookup o).getD []).map (movePiece (KeyRuns.phiOf tab))) k)).map fun x => x.left := by
  have hval := lookup_mergeTurnsW (compactProg S Pc) S.words (fun j => (⟨(leaf j).1, (leaf j).2⟩ :
      RT.Perms ⋊[actHom hτ.act hτ.mul] H)) h0 rail (compactTurns S Pc.length) (moveOrigins tab origs)
    (extendsW_refl S.words) (extendsW_refl _) k
  have horig : (fun o => ((moveOrigins tab origs).lookup o).getD []) =
      fun o => ((origs.lookup o).getD []).map (movePiece (KeyRuns.phiOf tab)) := by
    funext o
    unfold moveOrigins
    rw [lookup_map_snd]
    cases origs.lookup o <;> rfl
  rw [horig] at hval
  unfold tableOracle
  rw [getD_lookup_normTurns, routeMerged_turns]
  set Mx := mergeTurnsW (compactProg S Pc) S.words rail (compactTurns S Pc.length) (moveOrigins tab origs)
    (mergeKeys (compactTurns S Pc.length) (moveOrigins tab origs)) S.words with hMx
  set gw := groupWordValue Mx.2 (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) with hgw
  have hX : ((Mx.1.lookup k).getD (.lit [])).map gw = mergedOracle (compactProg S Pc)
      (pairValue hτ.act hτ.mul S.words leaf) rail (S.turns.map fun t => (t.1, t.2.shiftRefs Pc.length))
      (fun o => ((origs.lookup o).getD []).map (movePiece (KeyRuns.phiOf tab))) k := by
    rw [lookup_map_snd] at hval
    refine Eq.trans ?_ hval
    cases Mx.1.lookup k <;> rfl
  have hf : (fun m => (pairValue hτ.act hτ.mul Mx.2 leaf m).left) =
      (fun x : RT.Perms ⋊[actHom hτ.act hτ.mul] H => x.left) ∘ gw := rfl
  rw [hf, ← decoSel_map_map, ← normAt_map, hX]

variable (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

end Family

end SymPlGH.Record.Direct
