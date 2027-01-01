module

public import SymPlGH.Paper.Section14PlusDetachedReadout
public import SymPlGH.Paper.Section14PlusValueFacts

/-!
# The free parts of the bent maps of a detached tree (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The free part of a bent map through a list of ports `Y` (`bentFree`), the loop passing the string of `Y` from its
right followed by the cap of the dual colour with the loop, denotes the value `bentFreeV` of the strings of the ports
(`cden_bentFree`). By the law that the crossings of the colour with a list of strings depend only on the string
(`PassAppendLaw`), two lists of ports with the same string give free parts with the same value
(`bentFreeCongr_of_pws`); in particular the single port of the dual of a readout node `X^∨ Z X` and its three blocks
`X^∨`, `Z^∨`, `X` (`bentFreeCongr_readout`).

The values over the datum are carried to the summed terms of the data `Dt` by a hypothesis `hval`: expressions with
equal values over the datum have equal values in `Dt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (dimE : ℕ → ℕ)

/-- **The value of the free part of a bent map** through strings `Ys`: the dual colour beside the loop passing the
string of `Ys` from its right, then the cap of the dual colour with the loop beside the string. -/
def bentFreeV (s : Bool) (Ys : List Word) : NVal :=
  NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s true]) (Cat.crossLeftV dimE s false Ys))
    (NVal.tensor (NVal.capOf [Cat.colourLetter s false]) (NVal.idOn Ys.flatten))

theorem bentFreeV_src (s : Bool) (Ys : List Word) :
    (bentFreeV Cat dimE s Ys).src = [Cat.colourLetter s true] ++ (Ys.flatten ++ [Cat.colourLetter s false]) := by
  simp [bentFreeV, NVal.comp, NVal.tensor, NVal.idOn, PlusCatalogue.crossLeftV, crossLeftRevV_src]

theorem bentFreeV_tgt (s : Bool) (Ys : List Word) : (bentFreeV Cat dimE s Ys).tgt = Ys.flatten := by
  simp [bentFreeV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf]

variable {Cat ws dimE}

/-- **The free part of a bent map denotes its value** on the strings of its ports. -/
theorem cden_bentFree (h : PieceHyps Cat ws dimE) (s : Bool) (Y : List (ℕ × Bool)) (hY : ∀ p ∈ Y, Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (bentFree Cat ws s Y) (bentFreeV Cat dimE s (Y.map (portWordAt (Cat.plusProgram ws)))) := by
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort] at iAv
  have cr := cden_crossLeft h s Y hY
  have kA := cden_cap (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at kA
  have iY := cden_idPorts h Y
  rw [pws_eq] at iY
  have lY : Cat.Listed (Y.map (portWordAt (Cat.plusProgram ws))).flatten := by rw [← pws_eq]; exact h.pws Y
  refine cden_comp (dimE := dimE) (cden_tensor iAv cr) (cden_tensor kA iY) ?_ (h.dfits ?_)
  · simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.crossLeftV, crossLeftRevV_tgt,
      dualWord_colour (Cat := Cat) s]
  · simp only [NVal.tensor, NVal.idOn, PlusCatalogue.crossLeftV, crossLeftRevV_tgt, List.reverse_reverse,
      PlusCatalogue.listed_append]
    exact ⟨listed_colour s true, listed_cons_mk (Cat.colourLetter_mem s false) lY⟩

/-- **Two lists of ports with the same string give free parts with the same value**, under the law that the crossings
of the colour with a list of strings depend only on the string. -/
theorem bentFreeCongr_of_pws (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (h : PieceHyps Cat ws dimE) (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e')
    {Y Y' : List (ℕ × Bool)} (hY : ∀ p ∈ Y, Cat.PortOK ws p) (hY' : ∀ p ∈ Y', Cat.PortOK ws p)
    (hw : Cat.pws ws Y = Cat.pws ws Y') :
    BentFreeCongr Cat ws Dt X s Y Y' := by
  subst hX
  intro u v e ps he
  have c := cden_bentFree h s Y hY
  have c' := cden_bentFree h s Y' hY'
  have hw' : (Y.map (portWordAt (Cat.plusProgram ws))).flatten = (Y'.map (portWordAt (Cat.plusProgram ws))).flatten := by
    rw [← pws_eq, ← pws_eq, hw]
  have hold : ∀ a ∈ (Y.map (portWordAt (Cat.plusProgram ws))).flatten, a.1 ∈ Cat.oldNames := by
    intro a ha
    simp only [List.mem_flatten, List.mem_map] at ha
    obtain ⟨_, ⟨p, hp, rfl⟩, ha⟩ := ha
    exact (hY p hp).2 a ha
  have eV : NVal.EqOn dimE (bentFreeV Cat dimE s (Y.map (portWordAt (Cat.plusProgram ws))))
      (bentFreeV Cat dimE s (Y'.map (portWordAt (Cat.plusProgram ws)))) := by
    unfold bentFreeV
    rw [hw']
    refine NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (hPA s _ _ hw' hold)) (NVal.EqOn.refl _) ?_
    simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.crossLeftV, crossLeftRevV_tgt, dualWord_colour (Cat := Cat) s, hw']
  have lY : Cat.Listed (Y.map (portWordAt (Cat.plusProgram ws))).flatten := by rw [← pws_eq]; exact h.pws Y
  have fs : DFits dimE P (bentFreeV Cat dimE s (Y.map (portWordAt (Cat.plusProgram ws)))).src := by
    rw [bentFreeV_src]
    refine h.dfits ?_
    simp only [PlusCatalogue.listed_append]
    exact ⟨listed_colour s true, lY, listed_colour s false⟩
  have ft : DFits dimE P (bentFreeV Cat dimE s (Y.map (portWordAt (Cat.plusProgram ws)))).tgt := by
    rw [bentFreeV_tgt]; exact h.dfits lY
  obtain ⟨E₀, ps₀, h₀, -⟩ := c
  obtain ⟨hu, hv, hE⟩ := value_heq_of_cden c' (cden_bentFree h s Y hY) eV.symm
    (by rw [← eV.1]; exact fs) (by rw [← eV.2.1]; exact ft) he h₀
  subst hu hv
  exact ⟨E₀, ps₀, h₀, (hval e E₀ (eq_of_heq hE)).symm⟩

/-- **The free part of a bent map through the dual of a readout node `X^∨ Z X` is that through its three blocks**
`X^∨`, `Z^∨`, `X`: the colour crossing the single port of the node is the colour crossing the three blocks. -/
theorem bentFreeCongr_readout (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (hB : Backward ws) (h : PieceHyps Cat ws dimE)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') :
    ∀ (P' : ℕ) (xz : ℕ × ℕ), readoutSplit ws P' = some xz →
      Cat.flatW (ws.word P') = WordNode.dualWord (Cat.flatW (ws.word xz.1)) ++
        (Cat.flatW (ws.word xz.2) ++ Cat.flatW (ws.word xz.1)) →
      BentFreeCongr Cat ws Dt X s
        [(Cat.flatAddr ws xz.1, true), (Cat.flatAddr ws xz.2, true), (Cat.flatAddr ws xz.1, false)]
        [(Cat.flatAddr ws P', true)] := by
  intro P' xz hxz hsp
  obtain ⟨hp, hx, hz⟩ := readoutSplit_lt hB hxz
  refine bentFreeCongr_of_pws Dt X s hX h hPA hval ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h.portOK_flat hx true
    · exact h.portOK_flat hz true
    · exact h.portOK_flat hx false
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact h.portOK_flat hp true
  · simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, port_flat hx, port_flat hz,
      port_flat hp, ite_true, ite_false, Bool.false_eq_true, hsp, WordNode.dualWord_append, dualWord_dualWord,
      List.append_assoc]

end SymPlGH.Paper.Section14Record
