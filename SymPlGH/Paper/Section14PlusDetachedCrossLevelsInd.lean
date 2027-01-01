module

public import SymPlGH.Paper.Section14PlusDetachedCrossLevels
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus

/-!
# The letters of a string crossing the branch through all the levels of its wraps (Section 14.10, Lemma 14.47)

After cups placed later the disc of a crossing of the branch is, level by level, a wrap by a block of the string round
the next level, with cups at the ends of every level (`DetWrapsB`). Written out at any place, level by level: the disc
of the subtree stands at the path through all the levels, at the right lift past the whole string; the disc has the
variables, the top label (at that lift) and the output (conjugated by the string) of the disc of the subtree; the
letter `u` of the string goes from the cup of the wrap of its block (`crossCupP`) to the left identity of that wrap
(`crossLeftP`) with the move of the arm into the subtree (`crossMove`) and to a letter of the right identity with no
move; and the targets correspond: the left identities, the target of the disc of the subtree, the right identities
(`DetWrapsB.levels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {cD : CExpr P.R.signature} {yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐈𝐧" => inPC T P.X 𝐖
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐰𝐦" => WireMove T code act 𝐈𝐧 𝐎 P.X 𝐖 (plusPasses 𝐖) 1 cD yD
local notation "𝐰𝐩" w:arg => wordPerm T.σ (List.map P.X.letterOf w)

set_option maxHeartbeats 4000000 in
/-- **The levels of the wraps of a string crossing the branch, written out** at the place `oF` of the disc after cups
placed later, at the right lift `l`. -/
theorem DetWrapsB.levels (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹) (hW : Cat.WordsListed ws)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T P.X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    (he : Blank T P.X 𝐖 (flatten Cat ws (.ident []))) {s : Bool} {Dc : Disc Letter (Section14Composite.Piece P)}
    {rs : List (ℕ × Bool)} {E : List LetterEntry} {F : Disc Letter (Section14Composite.Piece P)}
    {E' : List LetterEntry} {σ : ℕ → ℕ} {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)}
    {Ec' : List LetterEntry} {σc : ℕ → ℕ} (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) :
    (∀ r ∈ rs, Cat.flatAddr ws r.1 < Cat.n1 ws) → BendsListed Cat (F.term 𝐊) →
    (∀ p e, FamDiscAt F p e → ∀ o, (runTgt 𝐖 (𝐅 e) o).length = (e.front 𝐊).length) →
    inLen 𝐖 (𝐅 Fc) = 3 →
    ∀ oF iF vbF (l : H), PosAtL 𝐎 1 cD (𝐅 F) oF iF vbF l →
      (∃ ic, PosAtL 𝐎 1 cD (𝐅 Fc) (compressedBase (𝐅 F) (wrapsPath Ws) oF) ic vbF (𝐰𝐩 (blocksW Cat ws rs) * l)) ∧
      CExpr.varKinds (𝐅 F) = CExpr.varKinds (𝐅 Fc) ∧
      (∀ y : List (Fin d), topCL code act 𝐈𝐧 𝐎 (𝐅 F) (y.take (nVars (𝐅 F))) l =
        topCL code act 𝐈𝐧 𝐎 (𝐅 Fc) (y.take (nVars (𝐅 Fc))) (𝐰𝐩 (blocksW Cat ws rs) * l)) ∧
      𝐎 (𝐅 F) = (𝐰𝐩 (blocksW Cat ws rs))⁻¹ * 𝐎 (𝐅 Fc) * 𝐰𝐩 (blocksW Cat ws rs) ∧
      inLen 𝐖 (𝐅 F) = 3 ∧
      (∀ g < (Dc.front 𝐊).length, ∀ z,
        ((runTgt 𝐖 (𝐅 Fc) (compressedBase (𝐅 F) (wrapsPath Ws) oF))[σc g]?).map Prod.fst = some z →
        ((runTgt 𝐖 (𝐅 F) oF).map Prod.fst)[σ ((blocksW Cat ws rs).length + g)]? = some z) ∧
      ∃ rightP : ℕ → ℕ × ℕ, ∀ u < (blocksW Cat ws rs).length,
        𝐰𝐦 (crossCupP Cat ws rs Ws (𝐅 F) oF u) (crossLeftP Cat ws s rs Ws (𝐅 F) oF u)
          (crossMove Cat ws T code act (blocksW Cat ws rs) (𝐅 Fc) yD vbF l u) ∧
        𝐰𝐦 (crossCupP Cat ws rs Ws (𝐅 F) oF u) (rightP u) 1 ∧
        ((runTgt 𝐖 (𝐅 F) oF).map Prod.fst)[σ u]? = some (crossLeftP Cat ws s rs Ws (𝐅 F) oF u) ∧
        ((runTgt 𝐖 (𝐅 F) oF).map Prod.fst)[σ ((blocksW Cat ws rs).length + (Dc.front 𝐊).length +
          ((blocksW Cat ws rs).length - 1 - u))]? = some (rightP u) := by
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X 𝐖 (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hlenC : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length :=
    fun C hC hb => (hcup C hC hb).2
  induction h with
  | nil _ =>
      intro _ _ _ hc3 oF iF vbF l hpos
      refine ⟨⟨iF, by simpa [compressedBase, wrapsPath, blocksW, PlusCatalogue.pws] using hpos⟩, rfl,
        fun y => by simp [blocksW, PlusCatalogue.pws], by simp [blocksW, PlusCatalogue.pws], hc3,
        fun g _ z hz => by simpa [blocksW, PlusCatalogue.pws, compressedBase, wrapsPath] using hz,
        fun _ => (0, 0), fun u hu => by simp [blocksW, PlusCatalogue.pws] at hu⟩
  | @cons r rs E F E' σ G b Wp t υ Eb Ws Fc Ec' σc hw hG hrec hEb hedge hσe hσm ih =>
      intro hq hbF hlen hc3 oF iF vbF l hpos
      subst hG
      have hX : Cat.Listed (Cat.pws ws [blockPort Cat ws r]) := pws_listedW Cat ws hW _
      have hqr : (blockPort Cat ws r).1 < Cat.n1 ws := hq r List.mem_cons_self
      have hXn : (Cat.pws ws [blockPort Cat ws r]).length = (portWordAt 𝐖 (blockPort Cat ws r)).length :=
        pws_single_length
      obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he hw hbF oF iF vbF l hpos
      obtain ⟨ib, hb⟩ := crossWrap_posInner hG
      rw [crossWrap_lift hσ hX] at hb
      have hlenb : ∀ p e, FamDiscAt b p e → ∀ o, (runTgt 𝐖 (𝐅 e) o).length = (e.front 𝐊).length :=
        fun p e hpe => hlen _ e (hw.famDiscAt.trans' (FamDiscAt.wrap hpe))
      obtain ⟨⟨ic, hPc⟩, hvk, htop, hout, hin3, hTM, rightP', hR⟩ :=
        ih (fun r' hr' => hq r' (List.mem_cons_of_mem _ hr'))
          (FamDiscAt.bendsListed (hw.famDiscAt.trans' (FamDiscAt.wrap .self)) hbF) hlenb hc3 _ ib vbF _ hb
      have hIA := EndWrap.insAgreeD (code := code) hact hone hcupB he hw hbF
      have hlev : ∀ L, compressedBase (𝐅 F) (Wp ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ L) oF =
          compressedBase (𝐅 b) L (compressedBase (𝐅 F) Wp oF +
            leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
              (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) +
            leafCount (CExpr.tensor (flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r]))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 (Cat.pws ws [blockPort Cat ws r]))))) +
            leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) := by
        intro L
        rw [List.append_assoc, compressedBase_append_of _ _ _ _ _ (EndWrap.sub hw),
          compressedBase_append_of _ _ _ _ _ (crossWrap_subI b), crossWrap_baseI]
      have hwp : 𝐰𝐩 (blocksW Cat ws (r :: rs)) = 𝐰𝐩 (blocksW Cat ws rs) * 𝐰𝐩 (Cat.pws ws [blockPort Cat ws r]) := by
        rw [blocksW_cons, List.map_append, wordPerm_append]
      have hN : (blocksW Cat ws (r :: rs)).length = (Cat.pws ws [blockPort Cat ws r]).length +
          (blocksW Cat ws rs).length := by
        rw [blocksW_cons, List.length_append]
      have hfr0 := crossWraps_front_length Cat ws s Dc rs
      refine ⟨⟨ic, by rw [show wrapsPath (Wp :: Ws) = Wp ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++
          wrapsPath Ws from rfl, hlev, hwp, mul_assoc]; exact hPc⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hIA.vars, crossWrap_varKinds, hvk]
      · intro y
        have hA := hIA.top y l
        rw [← hA, crossWrap_top hact hone hσ hX, crossWrap_nVars, List.take_take, min_self, htop y, hwp, mul_assoc]
      · rw [← hIA.output, crossWrap_out hσ hX, hout, hwp]; group
      · rw [← hIA.len, crossWrap_inLen]
      · intro g hg z hz
        rw [show wrapsPath (Wp :: Ws) = Wp ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++
          wrapsPath Ws from rfl, hlev] at hz
        have h2 := crossWrap_tgt_mid hX b _ _ (hTM g hg z hz)
        have h3 := EndWrap.tgtD hlenC hw hbF oF _ _ h2
        rw [hN, Nat.add_assoc, (hσm _ (by rw [hfr0]; omega))]
        exact h3
      · refine ⟨fun u => if u < (Cat.pws ws [blockPort Cat ws r]).length then
            (compressedBase (𝐅 F) Wp oF +
              leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
                (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) +
              leafCount (CExpr.tensor (flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r]))
                (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 (Cat.pws ws [blockPort Cat ws r]))))) +
              leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r]))) +
              leafCount (𝐅 b) + ((Cat.pws ws [blockPort Cat ws r]).length - 1 - u), 0)
          else rightP' (u - (Cat.pws ws [blockPort Cat ws r]).length), fun u hu => ?_⟩
        rw [hN] at hu
        by_cases hux : u < (Cat.pws ws [blockPort Cat ws r]).length
        · have hls : lensSplit (blockLens Cat ws (r :: rs)) u = (0, u) := by
            rw [blockLens_cons]; simp [lensSplit, hux]
          have hcp : crossCupP Cat ws (r :: rs) (Wp :: Ws) (𝐅 F) oF u = (compressedBase (𝐅 F) Wp oF + 3 + 2 * u, 0) := by
            unfold crossCupP; rw [hls]; rfl
          have hlp : crossLeftP Cat ws s (r :: rs) (Wp :: Ws) (𝐅 F) oF u =
              (compressedBase (𝐅 F) Wp oF +
                leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
                  (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) +
                leafCount (CExpr.tensor (flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r]))
                  (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 (Cat.pws ws [blockPort Cat ws r]))))) +
                u, 0) := by
            unfold crossLeftP; rw [hls]
            simp only [levelPath, List.getD_cons_zero]
            have := crossWrap_leftOff (Cat := Cat) (ws := ws) (s := s) r rfl
            congr 1; omega
          have hm := detWrap_left (T := T) (code := code) (X := P.X) (inProgram := 𝐈𝐧) (y := yD) hact hqr hX hG (j := u) (by rw [← hXn]; exact hux)
          rw [crossWrap_armMove hσ hact hX, htop, hout] at hm
          have hr := detWrap_right (T := T) (code := code) (X := P.X) (inProgram := 𝐈𝐧) (y := yD) hact hqr hX hG hin3 (j := u) (by rw [← hXn]; exact hux)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hcp, hlp, blocksW_cons, crossMove_head (hu := hux)]
            exact hm
          · beta_reduce
            rw [hcp, if_pos hux, hXn]
            exact hr
          · rw [(hσe u hux).1, hlp]
            exact EndWrap.tgtD hlenC hw hbF oF _ _ (crossWrap_tgt_left hX b _ hux)
          · beta_reduce
            rw [if_pos hux, hN, show (Cat.pws ws [blockPort Cat ws r]).length + (blocksW Cat ws rs).length +
                (Dc.front 𝐊).length + ((Cat.pws ws [blockPort Cat ws r]).length + (blocksW Cat ws rs).length - 1 - u) =
                (Cat.pws ws [blockPort Cat ws r]).length + ((crossWraps Cat ws s rs Dc).front 𝐊).length +
                  ((Cat.pws ws [blockPort Cat ws r]).length - 1 - u) by rw [hfr0]; omega,
              (hσe _ (by omega)).2]
            exact EndWrap.tgtD hlenC hw hbF oF _ _ (crossWrap_tgt_right hX b _ (by omega) (hlenb [] b .self _))
        · obtain ⟨u', rfl⟩ : ∃ u', u = (Cat.pws ws [blockPort Cat ws r]).length + u' :=
            ⟨u - (Cat.pws ws [blockPort Cat ws r]).length, by omega⟩
          have hu' : u' < (blocksW Cat ws rs).length := by omega
          have hls : lensSplit (blockLens Cat ws (r :: rs)) ((Cat.pws ws [blockPort Cat ws r]).length + u') =
              ((lensSplit (blockLens Cat ws rs) u').1 + 1, (lensSplit (blockLens Cat ws rs) u').2) := by
            rw [blockLens_cons]; simp [lensSplit]
          have hcp : crossCupP Cat ws (r :: rs) (Wp :: Ws) (𝐅 F) oF ((Cat.pws ws [blockPort Cat ws r]).length + u') =
              crossCupP Cat ws rs Ws (𝐅 b) (compressedBase (𝐅 F) Wp oF +
                leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
                  (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) +
                leafCount (CExpr.tensor (flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r]))
                  (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 (Cat.pws ws [blockPort Cat ws r]))))) +
                leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) u' := by
            unfold crossCupP; rw [hls]; simp only [levelPath]; rw [hlev]
          have hlp : crossLeftP Cat ws s (r :: rs) (Wp :: Ws) (𝐅 F) oF ((Cat.pws ws [blockPort Cat ws r]).length + u') =
              crossLeftP Cat ws s rs Ws (𝐅 b) (compressedBase (𝐅 F) Wp oF +
                leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
                  (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) +
                leafCount (CExpr.tensor (flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r]))
                  (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 (Cat.pws ws [blockPort Cat ws r]))))) +
                leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [blockPort Cat ws r])))) u' := by
            unfold crossLeftP; rw [hls]; simp only [levelPath, List.getD_cons_succ]; rw [hlev]
          obtain ⟨h1, h2, h3, h4⟩ := hR u' hu'
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hcp, hlp, blocksW_cons, crossMove_tail]
            exact h1
          · beta_reduce
            rw [hcp, if_neg hux, Nat.add_sub_cancel_left]
            exact h2
          · rw [hσm u' (by rw [hfr0]; omega), hlp]
            exact EndWrap.tgtD hlenC hw hbF oF _ _ (crossWrap_tgt_mid hX b _ _ h3)
          · beta_reduce
            rw [if_neg hux, Nat.add_sub_cancel_left, hN,
              show (Cat.pws ws [blockPort Cat ws r]).length + (blocksW Cat ws rs).length + (Dc.front 𝐊).length +
                ((Cat.pws ws [blockPort Cat ws r]).length + (blocksW Cat ws rs).length - 1 -
                  ((Cat.pws ws [blockPort Cat ws r]).length + u')) =
                (Cat.pws ws [blockPort Cat ws r]).length + ((blocksW Cat ws rs).length + (Dc.front 𝐊).length +
                  ((blocksW Cat ws rs).length - 1 - u')) by omega,
              hσm _ (by rw [hfr0]; omega)]
            exact EndWrap.tgtD hlenC hw hbF oF _ _ (crossWrap_tgt_mid hX b _ _ h4)

end SymPlGH.Paper.Section14Record
