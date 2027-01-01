module

public import SymPlGH.Paper.Section14PlusXcnPack
public import SymPlGH.Paper.Section14PlusWrapOwnFind

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- At a wrap, even a marker from the ordinary band rows yields the crossing
letter bound. Its cup must be the cup of this very entry. -/
theorem xcn_wrap_bound {u o : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r u = some Δ) (hv : Δ.Valid (plusKinds Cat r.program))
    (hpack : CrossLetterPack Cat K r (Record.wrapEs' Cat K r leg cands u o).1
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) u o).1
      (Record.bandRows Cat K r leg cands u o).1)
    (hsound : ∀ c ∈ (Record.bandRows Cat K r leg cands u o).1, BandRowIn (BandT Cat K r) Δ
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) u o).1 c)
    (hal : ∀ c ∈ (Record.bandRows Cat K r leg cands u o).1,
      BandKeyAlong Cat K r (Record.wrapEs' Cat K r leg cands u o).1 c)
    {port Y : Word} {chi : Term Letter (Piece P)} {da : Disc Letter (Piece P)} {p : List Step}
    (hf : (Disc.wrap port Y chi da, p) ∈ Δ.family) {k : OccKey}
    (he : (p, Y, k) ∈ (Record.wrapEs' Cat K r leg cands u o).1) :
    CrossLetterBound Cat K r (p,Y,k)
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) u o).1 := by
  rcases hpack _ he with ⟨c,hc,hpath⟩ | h
  · obtain ⟨S,hS,hcov,hT⟩ := hsound c hc
    have hsub : (Δ.term (plusKinds Cat r.program)).sub p =
        some ((Disc.wrap port Y chi da).term (plusKinds Cat r.program)) :=
      (Disc.family_sub _ Δ hv _ hf).1
    have hcup := BCup.sub (K := plusKinds Cat r.program) hS
    have hQ : c.1 = p ++ [Step.compL, Step.tens_r] := by
      rcases hpath with heq | heq
      · change c.1 = p at heq
        rw [heq, hsub] at hcup
        simp only [Disc.term, Option.some.injEq, reduceCtorEq] at hcup
      · exact heq
    have hS' : S = Y := by
      rw [hQ, Term.sub_append _ _ _ _ hsub] at hcup
      have hY : some (Term.atom ((plusKinds Cat r.program).cup Y)) =
          some (Term.atom ((plusKinds Cat r.program).cup S)) := hcup
      exact (cup_piece_inj (Term.atom.inj (Option.some.inj hY))).symm
    subst S
    obtain ⟨e,hem,hep,heq⟩ := hal c hc
    have hp : e.1 = p := by
      rcases hep with hep | hep
      · have hne := famSized_no_tens_r ((Record.wrapEs'_cover Cat K r leg cands u o).1 Δ hΔ)
          ((Record.wrapEs'_size Cat K r leg cands u o).1 Δ hΔ) hem (p ++ [Step.compL])
        apply False.elim
        apply hne
        rw [← hep, hQ, List.append_assoc]
        rfl
      · exact List.append_cancel_right (hep.symm.trans hQ)
    have he' : e = (p,Y,k) := List.inj_on_of_nodup_map (Record.wrapEs'_nodup Cat K r leg cands hΔ) hem he hp
    subst e
    unfold CrossLetterBound
    rw [heq]
    rw [hQ] at hcov
    exact ⟨hcov,hT⟩
  · exact h

end SymPlGH.Paper.Section14Composite
