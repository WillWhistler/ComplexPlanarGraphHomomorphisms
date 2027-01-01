module

public import SymPlGH.Even.Direct.TD.TDCapLiveL
public import SymPlGH.Even.Direct.Lifted.LiftedLiveCapRuns
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD

/-!
# The read entries of a live cap of the lifted elimination at the typed datum

Lemma 14.34, read at the lifts of Lemmas 14.24, 14.34 and 14.37.

At a cap of a state read at a right lift `ρ` whose runs of the two ports are typed at the admissible values and whose
read pairs are one letter, when the first port reads the same slots under the members of its runs and under the
reversed members of the second port, the two reads of every read pair have one slot (`slot_run_of_den` and the dual
law), so every read entry of the cap is a position carried at the typed datum as the carried entry it repeats
(`capLiveL_td_at`, from `tdCarried_capPair`): the condition of `CapLiveL` at `ρ` and `row`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) (d : ℕ)
variable [RT.PrincipalReaders]

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The read entries of a live cap of a state read at a right lift hold at the typed datum**
(Lemmas 14.24, 14.34 and 14.37): when the runs of the two ports of the cap state read at `ρ` are typed
at the admissible values, its read pairs are one letter and its two ports carry one member per run, every read entry
of the cap is carried at the typed datum when the carried entries are (the condition of `CapLiveL` at `ρ` and `row`,
the carried positions `VarCarriedL` at `SlotAtTD`). -/
theorem capLiveL_td_at (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (hDL : (𝓡).DualLaw)
    (outP : CExpr R₀.signature → H) (Adm : H → CExpr R₀.signature → (ℕ → 𝕄) → (ℕ → 𝕄) → Prop)
    (pl : H → ℕ × Bool → H) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
    (hPL : PortLiftsL P 𝓡 outP pl segs addr) {p' : ℕ × Bool} {x : NodeWG R₀.signature R₀} (ρ : H)
    (row : List (ℕ × Bool))
    (htyped : ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr →
      (∀ i < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false))
        ((id (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
          (p'.1, !p'.2) i) : H) * (((x.2.1.headD []).getD i .one).eval leaf fr).right)) ∧
      (∀ j < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs p').getD j (0, false))
        ((id (runLiftL P 𝓡 pl segs (permLift (rowPermL outP addr row) ρ) p' j) : H) *
          ((((x.2.1.drop 1).headD []).getD j .one).eval leaf fr).right)))
    (hpairs : CapReadsG (𝓡).M P segs ent p' x) (hl0 : (x.2.1.headD []).length = (segs p'.1).length)
    (hl1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length) :
    ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr →
      ((𝓡).den P (pl (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2))
          ((runSel segs (p'.1, !p'.2) (x.2.1.headD [])).map (AccTerm.eval leaf fr))).map (fun s => (s.2 : ℕ)) =
        ((𝓡).den P (pl (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2))
          ((runSel segs (p'.1, !p'.2) ((x.2.1.drop 1).headD []).reverse).map (AccTerm.eval leaf fr))).map
            (fun s => (s.2 : ℕ)) →
      ∀ (c : CExpr R₀.signature) (y : List (Fin d)),
        (∀ e ∈ x.2.2.2, VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) ρ c y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        ∀ e ∈ readEntries segs ent p' x,
          VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) ρ c y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  intro leaf fr hA hden c y hcar e he
  obtain ⟨i, hir, hie⟩ := List.mem_filterMap.mp he
  have hi : i < (x.2.1.headD []).length := List.mem_range.mp hir
  have hi' : i < (segs p'.1).length := lt_of_lt_of_eq hi hl0
  have hsome : (readEntry segs ent p' x i).isSome := by rw [hie]; rfl
  have hone := (hpairs i hi).1 hsome
  have hpw := portSegsW_pair segs p' hi'
  set sP := (portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)
  simp only [hpw] at hone
  obtain ⟨u, hu⟩ : ∃ u, decoWordAt P sP.1 (!sP.2) = [u] :=
    List.length_eq_one_iff.mp (by rw [length_decoWordAt]; exact hone)
  have huP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u] := by
    have := decoWordAt_not (P := P) sP.1 (!sP.2)
    rw [Bool.not_not, hu] at this
    simpa using this
  have hF : decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
      ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2 = [u] := by
    rw [hpw]; exact hu
  have hS : (𝓡).StepDual := stepDual_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.mate
  set lam := permLift (rowPermL outP addr row) ρ
  have hlift := runLiftL_flip_single P (𝓡) hS hPL lam p' hi' huP
  have h21 : (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i) : H) =
      T.σ (lo u.1) * (id (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i) : H) := by
    rw [hlift]
    show _ = T.σ (lo u.1) * (T.σ (lo (dualLetter u.1)) * _)
    rw [I.mate]
    exact (mul_inv_cancel_left _ _).symm
  have hrev : ((x.2.1.drop 1).headD []).reverse.getD i .one =
      ((x.2.1.drop 1).headD []).getD ((segs p'.1).length - 1 - i) .one := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by rw [hl1]; exact hi'), hl1]
  obtain ⟨r0, r1⟩ := htyped leaf fr hA
  have ha := r0 i hi'
  have hb : TypesPort T lo st (fun h => (pv h).right) P sP
      ((id (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i)) : H) *
        ((((x.2.1.drop 1).headD []).reverse.getD i .one).eval leaf fr).right) := by
    rw [hrev]
    exact r1 ((segs p'.1).length - 1 - i) (by omega)
  have hs0 := slot_run_of_den (𝓡) P segs (p'.1, !p'.2) (ms := x.2.1.headD [])
    (ms' := ((x.2.1.drop 1).headD []).reverse) hl0 (by rw [List.length_reverse, hl1]) (AccTerm.eval leaf fr) _ hden
    hi' hF
  have hslot : (((𝓡).sel (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i)
      (((x.2.1.headD []).getD i .one).eval leaf fr) u).2 : ℕ) =
      ((𝓡).sel (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i))
        ((((x.2.1.drop 1).headD []).reverse.getD i .one).eval leaf fr) (DecoLetter.dual u)).2 := by
    refine hs0.trans ?_
    rw [show runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i) =
      (𝓡).step (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i) ((𝓡).lo u.1)
        from h21]
    exact (hDL _ _ u).symm
  have hpair := tdCarried_capPair T lo tl loT hτ pv D₀ untyped hcount P κ st I hF huP h21 ha hb hslot (d := d)
  obtain ⟨t, ht, a, b, cE, cL, htE, rfl, hcase⟩ := readEntry_spec segs ent hie
  obtain ⟨k, l, hk, hl, a₀, v', l₀, rfl, hv, hT⟩ := hcar t ht
  refine ⟨some a₀, l, hk, hl, a₀, v', l₀, rfl, hv, ?_⟩
  rw [hl1] at hcase
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [htE] at hT
    exact (hpair (CExpr.read (T.lo l₀ a₀)) [v'] 0 (t.1.eval leaf fr)).1 hT
  · rw [htE] at hT
    exact (hpair (CExpr.read (T.lo l₀ a₀)) [v'] 0 (t.1.eval leaf fr)).2 hT

end TD

end SymPlGH.Record.Direct
