module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandLift
public import SymPlGH.Paper.Section14PlusDiscFamilyWireChiEnds
public import SymPlGH.Paper.Section14PlusDetachedSimWrap
public import SymPlGH.Paper.Section14PlusCrossChiShape

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {o i vb : ℕ} {l : H} {p xs : Word} {χ : Term Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐋" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐰" => WireMove T code act (𝐋) (𝐎) X (𝐖) (plusPasses 𝐖) ρ c y
local notation "𝐒" => WireSlice T code act (𝐋) (𝐎) X (𝐖) (plusPasses 𝐖) ρ c y
local notation "𝐗" => flatten Cat ws χ

def GateChiBound (Cat : PlusCatalogue P) (ws : WordProgram) (χ : Term Letter (Section14Composite.Piece P)) :=
  ∀ q : ℕ × Bool, ((∃ s, χ = chiTerm Cat ws s [q]) ∨
    ∃ oR oL, χ = rotChi Cat ws oR oL q ∧ (oR ≠ none ∨ oL ≠ none)) → q.1 < Cat.n1 ws

private theorem gate_wire_none (hact : ∀ t, act t 1 = 1) {q : ℕ × Bool}
    (hl : Cat.Listed (Cat.pws ws [q]))
    (hpos : PosAtL (𝐎) ρ c (flatten Cat ws (rotChi Cat ws none none q)) o i vb l) :
    𝐒 (flatten Cat ws (rotChi Cat ws none none q)) o 0 0 (portWordAt 𝐖 q).length := by
  have h0 : Cat.Listed [] := fun a h => by cases h
  have hslice (a : ℕ) : 𝐒 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))) a 0 0
      (portWordAt 𝐖 q).length := by
    apply WireSlice.of_ends (rotPos_ends Cat ws _ _)
    rw [bandIds_tgt Cat ws _ hl, pws_single_length]
  simp only [rotChi, sideChi, rotSideColours, flatten] at hpos ⊢
  refine WireSlice.comp (r := 0) ?_ ?_ hpos.wireBands hact ?_
  · refine WireSlice.tensor_right (hslice _) ?_ ?_
    · rw [rotPos_ends, bandIds_tgt Cat ws _ h0]; rfl
    · rw [bandIds_tgt Cat ws _ h0]; rfl
  · exact (hslice _).tensor_left _
  · simp only [OccFree, rotPos_idFree, Bool.and_self]

private theorem gate_wire_shape (hact : ∀ t, act t 1 = 1) (hw : Cat.WordsListed ws)
    (hs : PlusCrossChiShape Cat ws p χ xs) (hq : GateChiBound Cat ws χ)
    (hl : Cat.Listed xs) (hpos : PosAtL (𝐎) ρ c (𝐗) o i vb l) :
    Cat.Listed p ∧ OccFree (𝐗) = true ∧ (runSrc 𝐖 (𝐗) o).length = p.length + xs.length ∧
      (runTgt 𝐖 (𝐗) o).length = xs.length + p.length ∧ 𝐒 (𝐗) o p.length 0 xs.length := by
  rcases hs with ⟨s,q,rfl,rfl,rfl⟩ | ⟨oR,oL,q,rfl,rfl,rfl⟩
  · have h := hq q (.inl ⟨s,rfl⟩)
    rw [pws_single_length]
    exact ⟨detListed_detPort s, chiTerm_occFree, chiTerm_src_length h o, chiTerm_tgt_length h o,
      wireSlice_chiTerm hact h hpos⟩
  · have hlist (side : Option (RotSide P)) : Cat.Listed (rotSideColours Cat side) := by
      cases side with
      | none => intro a h; cases h
      | some sp =>
        intro a h
        simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact Cat.colourLetter_mem _ _
    have hc := rotChi_wireEnds hw q oR oL o
    rw [pws_single_length]
    refine ⟨PlusCatalogue.listed_append.mpr ⟨hlist _,hlist _⟩, hc.1,hc.2.1,hc.2.2,?_⟩
    by_cases h : oR ≠ none ∨ oL ≠ none
    · exact wireSlice_rotChi hact (hq q (.inr ⟨oR,oL,rfl,h⟩)) hl hpos
    · push Not at h
      obtain ⟨rfl,rfl⟩ := h
      exact gate_wire_none hact hl hpos

variable {b : CExpr P.R.signature} {turn : ℕ × ℕ → ℕ → Prop}

local notation "𝐞" => FeedsTurn T code act (𝐋) (𝐎) X (𝐖) (plusPasses 𝐖) ρ c y turn
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws p)
local notation "𝐢" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws xs)
local notation "𝐣" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord xs))
local notation "𝐂" => CExpr.tensor 𝐢₀ (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws xs))
local notation "𝐈" => CExpr.tensor (𝐗) (𝐣)
local notation "𝐄" => CExpr.comp (𝐂) (.comp (𝐈) (.tensor (𝐢) (.tensor b (𝐣))))
local notation "𝐠" => topCL code act (𝐋) (𝐎) b
  ((y.drop (vb + nVars (𝐂) + nVars (𝐈))).take (nVars b)) (permLift ((𝐎) (𝐣)) l)
local notation "𝐝" => bandRightW (fun x => X.letterOf (dualLetter x)) xs
local notation "𝐫" => leftLift T.σ (vd ++ (𝐝)) l

theorem crossGate_wire_lift (hact : ∀ t, act t 1 = 1) (hw : Cat.WordsListed ws)
    (hs : PlusCrossChiShape Cat ws p χ xs) (hq : GateChiBound Cat ws χ) (hl : Cat.Listed xs)
    (hpos : PosAtL (𝐎) ρ c (𝐄) o i vb l)
    {up vd : List (Fin P.R.letters)} (hb : CExpr.Typed X (𝐖) b up vd)
    {wP' : List (Fin P.R.letters)} (hχ : CExpr.Typed X (𝐖) (𝐗) (wP' ++ xs.map X.letterOf) (xs.map X.letterOf ++ up))
    {fr : List ℕ} (hfr : FrontFeeds (𝐖) (𝐞) (𝐄) o fr)
    {g : RT.Perms} (hg : (𝐠) = g) {j : ℕ} {x : Letter} (hx : xs[j]? = some x) :
    (∃ w, 𝐰 (o + leafCount (𝐢₀) + 2*j, 0) w
        (moveAtEquiv g (T.lo (leftLift T.σ ((xs.drop j).map X.letterOf) (𝐫)) (X.letterOf x))) ∧
        turn w (fr.getD j 0)) ∧
      (∃ w, 𝐰 (o + leafCount (𝐢₀) + 2*j, 0) w 1 ∧ turn w (fr.getD (xs.length + vd.length + (xs.length-1-j)) 0)) := by
  obtain ⟨hp,hfree,hsrc,htgt,hsl⟩ := gate_wire_shape (code := code) (y := y) hact hw hs hq hl hpos.compR.compL.tens_l
  have hp₀ := bandIds_tgt Cat ws _ hp o
  have hd : Cat.Listed (WordNode.dualWord xs) := PlusCatalogue.listed_dual.mpr hl
  have hp' := (bandIds_single Cat ws xs hl)
  have hps : (Section14Composite.leafPorts Cat ws xs).length = xs.length := List.length_map _
  have hd' : (WordNode.dualWord xs).length = xs.length := by simp [WordNode.dualWord]
  have hs₁ := (bandIds_inLen Cat ws xs hl).trans hps.symm
  have hs₂ := (bandIds_inLen Cat ws _ hd).trans (hd'.trans hps.symm)
  have hj : j < (Section14Composite.leafPorts Cat ws xs).length := by rw [hps]; exact (List.getElem?_eq_some_iff.mp hx).1
  have hin : inLen (𝐖) b = p.length := by
    have ht := (hχ.lengths (o + leafCount (𝐂))).2
    have hu := (hb.lengths 0).1
    rw [length_runSrc] at hu
    rw [List.length_append, List.length_map] at ht
    exact hu.trans (Nat.add_left_cancel (ht.symm.trans htgt))
  have hh := hpos.wireBands (T := T) (code := code) (act := act) (inProgram := (𝐋)) (X := X)
    (ws := (𝐖)) (passes := plusPasses (𝐖)) (y := y)
  obtain ⟨a,ha,hL⟩ := hh.rotWrapLeft hact hp' hp₀ (IsIdTree.idPorts Cat ws _) (IsIdTree.idPorts Cat ws _)
    hfree (by rw [hps]; exact hsl) hs₁ hj
  obtain ⟨a',ha',hR⟩ := hh.rotWrapRight hact hp' hp₀ (IsIdTree.idPorts Cat ws _) (IsIdTree.idPorts Cat ws _)
    hfree (by rw [hps]; exact hsrc) (by rw [hps]; exact htgt) hs₁ hs₂ hin hj
  have ht (t : ℕ) : (runTgt (𝐖) b t).length = vd.length := (hb.lengths t).2
  obtain ⟨ed,ps,he⟩ := hb
  have ho : outLettersC X (𝐖) b = vd := (outLettersC_spec X (𝐖) b he).symm
  have hdmap : outLettersC X (𝐖) (𝐣) = (𝐝) := by
    rw [bandIds_out Cat ws X _ hd, bandRightW_eq_reverse]
    simp [WordNode.dualWord, List.map_reverse, dualLetter, Function.comp_def]
  have hA : (T.word (inLettersC X (𝐖) (𝐢))
      (permLift ((𝐋) (𝐢)) (permLift ((𝐎) (.tensor b (𝐣))) l)))[j]? =
      some (T.lo (leftLift T.σ ((xs.drop j).map X.letterOf) (𝐫)) (X.letterOf x)) := by
    simp only [inPC, outPC, bandIds_in Cat ws X xs hl, outLettersC, ho, hdmap]
    exact band_word_get T X.letterOf xs (𝐫) hx
  have hnv : nVars b ≤ nVars (.tensor b (𝐣)) := by
    simp only [nVars, CExpr.varKinds, List.length_append, Nat.le_add_right]
  rw [armMove, topCL_tensor_free_right code act (𝐋) (𝐎) hact b _ (bandIds_free Cat ws _),
    List.take_take, min_eq_left hnv, bandIds_zero Cat ws _, Nat.add_zero, hg, hA] at hL
  rw [hps] at ha'
  have ht₁ := bandIds_tgt Cat ws _ hl
  constructor
  · apply FeedsTurn.along _ hL
    apply hfr.comp_right.comp_right j
    rw [runTgt, List.map_append, List.getElem?_append_left (by rw [List.length_map, ht₁]; omega)]
    exact ha
  · apply FeedsTurn.along _ hR
    apply hfr.comp_right.comp_right (xs.length + vd.length + (xs.length - 1 - j))
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by rw [List.length_map, ht₁]; omega),
      List.length_map, ht₁, List.getElem?_append_right (by rw [List.length_map, ht]; omega),
      List.length_map, ht, show xs.length + vd.length + (xs.length - 1 - j) - xs.length - vd.length =
        xs.length - 1 - j by omega]
    exact ha'

end SymPlGH.Paper.Section14Record
