module

public import SymPlGH.Paper.Section14PlusDiscFamilyLamProg

/-!
# The written-out local tensor of a disc of the family of `D⁺`, as a program (Lemma 14.36)

From the tokens of a symbolic disc that spells a disc, the disc number `t` of the family of the disc, a construction
(C1) with a local tensor in its port whose strings are short, has its local tensor written out by a program
(`lamGP`, `lamGP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (WInfo wIsB windowsOf TB)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData}

/-! ## The family is the pruned family with no pruning -/

section Generic

variable {W A : Type}

mutual
theorem discPrunedFamily_nopr : ∀ d : Disc W A, discPrunedFamily (fun _ => false) d = d.family
  | .local p none b => by simp [discPrunedFamily, Disc.family, bodyPrunedFamily_nopr b]
  | .local p (some l) b => by simp [discPrunedFamily, Disc.family, bodyPrunedFamily_nopr b]
  | .wrap p X chi d => by simp [discPrunedFamily, Disc.family, discPrunedFamily_nopr d]
  | .bend X => by simp [discPrunedFamily, Disc.family]
  | .pairing d L Y R pp => by simp [discPrunedFamily, Disc.family, discPrunedFamily_nopr d]
  | .bendFront q d X => by simp [discPrunedFamily, Disc.family, discPrunedFamily_nopr d]

theorem bodyPrunedFamily_nopr : ∀ b : Body W A, bodyPrunedFamily (fun _ => false) b = b.family
  | .nil => by simp [bodyPrunedFamily, Body.family]
  | .disc d r => by simp [bodyPrunedFamily, Body.family, discPrunedFamily_nopr d, bodyPrunedFamily_nopr r]
  | .leg w r => by simp [bodyPrunedFamily, Body.family, bodyPrunedFamily_nopr r]
end

end Generic

/-! ## Short strings from the strings of the local tensor it spells -/

variable (Cat : PlusCatalogue P) (ws : WordProgram) (N : ℕ)

theorem portsShort_of_literal : ∀ {l : STerm P} {l' : Term Letter (Piece P)},
    TermRel (spellW Cat ws) (LocalRep Cat ws) l l' → (∀ v ∈ l'.idents, v.length ≤ N) →
    (∀ a ∈ l'.parts, a.kind ≠ .local → a.tgt.length ≤ N) → PortsShort Cat ws N l
  | .atom a, .atom a', h, _, hp => by
      intro hk q hq
      have hk' : a'.kind ≠ .local := by rw [← h.1.1]; exact hk
      have h1 := port_le_spell Cat ws hq
      rw [h.1.2.2.1] at h1
      have := hp a' (by simp [Term.parts]) hk'
      omega
  | .ident w, .ident w', h, hi, _ => by
      intro q hq
      have h1 := port_le_spell Cat ws hq
      rw [show spellW Cat ws w = w' from h] at h1
      have := hi w' (by simp [Term.idents])
      omega
  | .comp f g, .comp f' g', h, hi, hp =>
      ⟨portsShort_of_literal h.1 (fun v hv => hi v (by simp [Term.idents, hv]))
          (fun a ha => hp a (by simp [Term.parts, ha])),
        portsShort_of_literal h.2 (fun v hv => hi v (by simp [Term.idents, hv]))
          (fun a ha => hp a (by simp [Term.parts, ha]))⟩
  | .tensor f g, .tensor f' g', h, hi, hp =>
      ⟨portsShort_of_literal h.1 (fun v hv => hi v (by simp [Term.idents, hv]))
          (fun a ha => hp a (by simp [Term.parts, ha])),
        portsShort_of_literal h.2 (fun v hv => hi v (by simp [Term.idents, hv]))
          (fun a ha => hp a (by simp [Term.parts, ha]))⟩
  | .atom _, .ident _, h, _, _ => h.elim
  | .atom _, .comp _ _, h, _, _ => h.elim
  | .atom _, .tensor _ _, h, _, _ => h.elim
  | .ident _, .atom _, h, _, _ => h.elim
  | .ident _, .comp _ _, h, _, _ => h.elim
  | .ident _, .tensor _ _, h, _, _ => h.elim
  | .comp _ _, .atom _, h, _, _ => h.elim
  | .comp _ _, .ident _, h, _, _ => h.elim
  | .comp _ _, .tensor _ _, h, _, _ => h.elim
  | .tensor _ _, .atom _, h, _, _ => h.elim
  | .tensor _ _, .ident _, h, _, _ => h.elim
  | .tensor _ _, .comp _ _, h, _, _ => h.elim

/-! ## The program -/

section Prog

variable {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (tP : Program I ℕ eI NB)
  (winsP : Program I (List WInfo) eI wIsB) (n0P : Program I ℕ eI NB) (b : ℕ) (letters : List Letter)

/-- The tokens of the local tensor in the port of the disc number `t` of the family. -/
def lamToksP : Program I (List (DTok P)) eI (dtoksBits P) :=
  (projectFirst _ _).comp (takeDTreesP (dropP (natProgram 1) (ndsP toksP tP)))

/-- **The written-out local tensor in the port of the disc number `t` of the family**, as a program. -/
def lamGP : Program I (CExpr P.R.signature) eI compressBits :=
  exprOfTokensProgram P.R.signature
    (getDP (natProgram 0) (flatFoldP b letters (lamToksP toksP tP) (winsP.fanout n0P)) [])

end Prog

/-- **The program writes out the local tensor in the port of the disc number `t` of the family of a disc**, from the
tokens of a symbolic disc that spells it, where its strings have at most `b` letters. -/
theorem lamGP_run {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P))
    (tP : Program I ℕ eI NB) (winsP : Program I (List WInfo) eI wIsB) (n0P : Program I ℕ eI NB) (b : ℕ) (x : I)
    {Δs : SDisc P} {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) (ht : toksP.run x = Disc.stoks Cat ws Δs)
    (hw : winsP.run x = windowsOf b (Cat.plusProgram ws)) (hn : n0P.run x = Cat.n0 ws)
    {t : ℕ} (htt : tP.run x = t) {p : Word} {l : Term Letter (Piece P)} {bb : Body Letter (Piece P)} {pos : List Step}
    (hfam : Δ.family[t]? = some (.local p (some l) bb, pos))
    (hi : ∀ v ∈ l.idents, v.length ≤ b) (hp : ∀ a ∈ l.parts, a.kind ≠ .local → a.tgt.length ≤ b) :
    (lamGP toksP tP winsP n0P b Cat.letters).run x = flatten Cat ws l := by
  -- the symbolic disc number `t`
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
  have hls : TermRel (spellW Cat ws) (LocalRep Cat ws) ls l := hrel1.2.1
  -- its tokens
  have hfs : (Δs.family.map Prod.fst)[t]? = some (.local ps (some ls) bs) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hts]; exact congrArg some hes1
  obtain ⟨rest, hnds⟩ := nds_disc Cat ws Δs [] t _ hfs
  rw [List.append_nil] at hnds
  have hlt : (lamToksP toksP tP).run x = Term.stoks ls := by
    simp only [lamToksP, Program.comp_run, projectFirst_run, takeDTreesP_run, dropP_run, natProgram_run, ndsP_run, ht,
      htt, hnds]
    simp only [Disc.stoks, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [takeDTrees_term]
  have hfold := rpFold b (windowsOf b (Cat.plusProgram ws)) (Cat.n0 ws) (lamLfOf (Cat.n0 ws) Cat.letters) ls []
  have hflat := sFlatT_rel Cat ws b hls (portsShort_of_literal Cat ws b hls hi hp)
  apply exprOfTokensProgram_run
  simp only [getDP_run, natProgram_run, flatFoldP_run, hlt, Program.fanout_run, hw, hn, hfold,
    List.getD_cons_zero]
  exact hflat

end SymPlGH.Paper.Section14Record
