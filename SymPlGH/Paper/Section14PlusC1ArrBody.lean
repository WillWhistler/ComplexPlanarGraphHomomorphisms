module

public import SymPlGH.Paper.Section14PlusC1ArrProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyLamRun

/-!
# The code of the arrangement of the body of a disc of the family, as a program (proof of Lemma 14.36)

From the tokens of a symbolic disc that spells a disc, the disc number `t` of the family of the disc, a construction
(C1) with a local tensor in its port, has the tokens of its body printed by a program (`c1BodyToksP`,
`c1BodyToksP_run`), and so the items of the arrangement of its body cut at bounded words (`c1ArrItemsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (WInfo wIsB windowsOf PB)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

variable {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (tP : Program I ℕ eI NB)

/-- **The tokens of the body of the disc number `t` of the family.** -/
def c1BodyToksP : Program I (List (DTok P)) eI (dtoksBits P) :=
  (projectFirst _ _).comp (takeDTreesP ((projectSecond _ _).comp (takeDTreesP (dropP (natProgram 1) (ndsP toksP tP)))))

/-- **The program prints the tokens of the body of the disc number `t` of the family of a disc**, a construction
(C1) with a local tensor in its port, from the tokens of a symbolic disc that spells it: those of a symbolic body
that spells the body. -/
theorem c1BodyToksP_run (x : I) {Δs : SDisc P} {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ)
    (ht : toksP.run x = Disc.stoks Cat ws Δs) {t : ℕ} (htt : tP.run x = t) {p : Word} {l : Term Letter (Piece P)}
    {bb : Body Letter (Piece P)} {pos : List Step} (hfam : Δ.family[t]? = some (.local p (some l) bb, pos)) :
    ∃ bs : SBody P, BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs bb ∧
      (c1BodyToksP toksP tP).run x = Body.stoks Cat ws bs := by
  have hrel := discPrunedFamily_rel (fun _ : SDisc P => false) (fun _ : Disc Letter (Piece P) => false)
    (fun _ _ _ => rfl) Δs Δ h
  rw [discPrunedFamily_nopr, discPrunedFamily_nopr] at hrel
  have hlen := hrel.length_eq
  have ht' : t < Δ.family.length := (List.getElem?_eq_some_iff.mp hfam).1
  have hts : t < Δs.family.length := by omega
  have hpair := List.forall₂_iff_get.mp hrel |>.2 t hts ht'
  have hget : Δ.family[t] = (.local p (some l) bb, pos) := (List.getElem?_eq_some_iff.mp hfam).2
  set es := Δs.family[t] with hes
  have hrel1 : DRel Cat ws es.1 (.local p (some l) bb) := by
    have := hpair.1; simp only [List.get_eq_getElem] at this; rw [hget] at this; exact this
  obtain ⟨ps, ls, bs, hes1⟩ : ∃ ps ls bs, es.1 = .local ps (some ls) bs := by
    rcases hE : es.1 with ⟨ps, _ | ls, bs⟩ | _ | _ | _ | _ <;> rw [hE] at hrel1 <;>
      first | exact ⟨ps, ls, bs, rfl⟩ | exact hrel1.elim
  rw [hes1] at hrel1
  have hfs : (Δs.family.map Prod.fst)[t]? = some (.local ps (some ls) bs) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hts]; exact congrArg some hes1
  obtain ⟨rest, hnds⟩ := nds_disc Cat ws Δs [] t _ hfs
  rw [List.append_nil] at hnds
  refine ⟨bs, hrel1.2.2, ?_⟩
  simp only [c1BodyToksP, Program.comp_run, projectFirst_run, projectSecond_run, takeDTreesP_run, dropP_run,
    natProgram_run, ndsP_run, ht, htt, hnds]
  simp only [Disc.stoks, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  rw [takeDTrees_term, takeDTrees_body]

variable {n N Dn : ℕ} (letterP : Program Letter ℕ PB natBitEncoding) (wins : Program I (List WInfo) eI wIsB)

/-- **The cut items of the arrangement of the body of the disc number `t` of the family**, with no words at the discs
and the legs: those of the body read in the letters (`arrBodyItems`). -/
theorem c1ArrItemsP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val) (x : I)
    (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) (ht : toksP.run x = Disc.stoks Cat ws Δs) {t : ℕ} (htt : tP.run x = t) {p : Word}
    {l : Term Letter (Piece P)} {bb : Body Letter (Piece P)} {pos : List Step}
    (hfam : Δ.family[t]? = some (.local p (some l) bb, pos)) :
    (arrItemsP n N Dn letterP (c1BodyToksP toksP tP) wins).run x = itemsClip (arrBodyItems Cat ws lo bb) := by
  obtain ⟨bs, hbs, hb⟩ := c1BodyToksP_run Cat ws toksP tP x h ht htt hfam
  exact arrItemsP_run Cat ws letterP (c1BodyToksP toksP tP) wins lo hlo x hw hbs hb

end SymPlGH.Paper.Section14Record
