module

public import SymPlGH.Paper.Section14PlusDetachedNodeStep
public import SymPlGH.Paper.Section14PlusDetachedNodeImgAt
public import SymPlGH.Paper.Section14PlusDetachedReadoutBase
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-!
# The invariant of a detached tree from the invariant of its tree (Section 14.10, Lemma 14.47)

At a detached tree standing in `D⁺`, the facts of its expansion (`Record.DetNodeFacts`: the shapes of its three local
tensors, the permutations of their outputs, the letters of the target of the tree map read at the disc of the tree, the
letters off the colour wires and the variables at its places) and the invariant of its tree (`Record.DetSubInv`) give
the invariant of its disc (`Record.nodeInvDisc_detached_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (U : ℕ × ℕ → Prop) (yT yD : List (Fin d))
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐭𝐜" => topCL code act 𝐈 𝐎

/-- **The facts of a detached tree standing at the leaf `o`**: its string crosses ports of the program; the leaves,
the letters at the ends, the bands and the output permutations of its three local tensors; the output permutation and
the letters of the target of its tree map, read at the disc of the tree; its letters of `U` on the colour wires (none),
on `χ_Y` and on `1_Y` (on letters of the string carried by the target of the tree map); and at every place of the node
and of its disc the variables of `incl`, `one` and the tree agree, and `two` carries the label `1`. -/
def Record.DetNodeFacts (i o : ℕ) : Prop :=
  ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
    r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
    Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
    Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
    Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
    Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
    (∀ q ∈ (Cat.ports r.program (dualItems l)).reverse, q.1 < Cat.n1 r.program) ∧
    leafCount incl = (Cat.wl m).length + 5 ∧ leafCount one = 4 ∧ leafCount two = 5 ∧
    (∀ o', runSrc 𝐖 one o' = []) ∧ (∀ o', (runSrc 𝐖 two o').length = 2) ∧ (∀ o', runTgt 𝐖 two o' = []) ∧
    BandsOne T code act 𝐈 𝐎 P.X 𝐖 incl ∧ BandsOne T code act 𝐈 𝐎 P.X 𝐖 one ∧ BandsOne T code act 𝐈 𝐎 P.X 𝐖 two ∧
    (∀ ρ v y j, movesPerm (srcMoves T code act 𝐈 𝐎 P.X 𝐖 ρ incl v y j) = 1) ∧
    𝐎 incl = 1 ∧ 𝐎 one = 1 ∧ 𝐎 two = 1 ∧ 𝐎 tm = 𝐎 (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) ∧
    (∀ (o' k : ℕ) (a : (ℕ × ℕ) × Bool), (runTgt 𝐖 tm o')[k]? = some a →
      ∃ dI, detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 o' (Record.gapPlan Cat K r) [] a.1 = some dI) ∧
    ¬ U (o + leafCount incl, 0) ∧ ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm, 0) ∧
    ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm + 1, 0) ∧
    (∀ x ∈ (runTgt 𝐖 one (o + leafCount incl + 1)).map Prod.fst, ¬ U x) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), crossLeftIdx Cat r.program (Cat.side m) false
          (Cat.ports r.program (dualItems l)).reverse (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) x =
          some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
        leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), identsLetter (portLens 𝐖 (Cat.ports r.program (dualItems l)))
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
            leafCount two)) x.2 = some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program (dualItems l)))
        (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
          leafCount two))[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a ∧ U a.1) ∧
    (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (𝐱 i) o iT vbT lT →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        (yT.drop vbT).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
        (yT.drop (vbT + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one) ∧
        (yT.drop (vbT + nVars incl + nVars one)).take (nVars tm) =
          (yD.drop (vbD + nVars incl + nVars one + nVars two)).take (nVars tm) ∧
        (∀ ρ, 𝐭𝐜 two ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) ∧
        (∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1))

variable {Cat K r leg cands ext T code act U yT yD Δr} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

theorem detEntries_pos_nil {i o : ℕ} {t : RTree} {m : Letter} {l : List Item}
    {Δ : Disc Letter (Section14Composite.Piece P)} {e : LetterEntry}
    (he : e ∈ Record.detEntries Cat K r i t m l Δ o) : e.1 = [] := by
  obtain ⟨x, j, -, rfl⟩ := idxEntries_one he
  rfl

theorem detSubEntries_pos_nil {tm : CExpr P.R.signature} {D : Disc Letter (Section14Composite.Piece P)} {oT : ℕ}
    {im : ℕ × ℕ → Option DImg} {e : LetterEntry} (he : e ∈ detSubEntries Cat r tm D oT im) : e.1 = [] := by
  obtain ⟨x, j, -, rfl⟩ := idxEntries_one he
  rfl

/-- **A letter of `U` in the expansion of a node is a letter of a leaf of the expansion.** -/
theorem leafLet_of_node {i o iT vbT : ℕ} (hT : PosAt (Record.plusD Cat K r) (𝐱 i) o iT vbT)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x) {x : ℕ × ℕ} (hx : U x)
    (h1 : o ≤ x.1) (h2 : x.1 < o + leafCount (𝐱 i)) : LeafLet 𝐖 (𝐱 i) o x := by
  obtain ⟨e, he, he1, hmem⟩ := hUl x hx
  exact ⟨e, hT.leaf_of_range he (by omega) (by omega), he1, hmem⟩

set_option maxHeartbeats 16000000 in
/-- **The step of a detached tree**: from the facts of the node and the invariant of its tree at every counter, leaf
and list of positions of cups, the invariant of its disc. -/
theorem Record.nodeInvDisc_detached_of {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hnode : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
      inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (htree : ∀ s j oT G, Record.DetSubInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr
      i s t j oT G)
    (hfacts : Record.DetNodeFacts Cat K r leg cands ext T code act U yT yD Δr i o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  obtain ⟨m, l, incl, one, tm, two, jt, hsrc, hl, hI, hO, htm, h2, hx⟩ := Record.xAt_detached hw he
  have hl0 := hlink
  obtain ⟨Δ0, hΔ0, -⟩ := hl0
  obtain ⟨incl', one', two', dt, jd, hI', hO', hdt, h2', hΔeq⟩ := Record.detached_discEq he hsrc hΔ0
  have hocc : ∀ j, Cat.occAt r.program leg i j = Cat.occAt r.program (rleg) i j := by
    intro j
    have : leg i j = rleg i j := funext fun o => funext fun a => (hleg j o a).symm
    funext k u v
    simp only [PlusCatalogue.occAt, this]
  rw [hocc] at hI' hO' h2'
  rw [hI, Option.some.injEq] at hI'
  rw [hO, Option.some.injEq] at hO'
  have hjd : jt = jd := treeMap_detTree_snd Cat r.program (rleg) leg i (Cat.side m) t 2 _ htm hdt
  subst hI' hO' hjd
  rw [h2, Option.some.injEq] at h2'
  subst h2'
  subst hΔeq
  obtain ⟨hps, hLi, hLo, hL2, honeS, htwoS, htwoT0, hbI, hbO, hb2, hinclS, hoI, hoO, hoT2, hoTm, htot,
    hnoA, hnoB, hnoA2, hnoO, hCLf, hIYf, hUa, hplace⟩ := hfacts t w m l incl one tm two jt he hsrc hl hI hO htm h2
  obtain ⟨Fdt, Ed', Wp, s', τ, fdt, hwr, hfam, hdtH, hστ, hroot', hlmTop, hlmTree⟩ :=
    Record.detached_histLm (extCov := extCov) (Δr := Δr) he hsrc hl hΔ0 hE hext hap hmap1 hlink
  -- the places of the disc of the node
  have hvF := hfam.valid hvr
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
      (.disc Fdt .nil)) = .comp (detTopE Cat r.program (Cat.side m) incl one two)
        (.tensor (𝐅 Fdt) (flatten Cat r.program (.ident []))) := rfl
  rw [hGt] at hG
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (.comp (detTopE Cat r.program (Cat.side m) incl one two)
      (.tensor (𝐅 Fdt) (flatten Cat r.program (.ident [])))) := by
    rw [compressedSub_append_bind, hF, ← hGt]; exact EndWrap.sub hwr
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbT : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (detTopE Cat r.program (Cat.side m) incl one two) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  -- the tree at its place
  have hxE : 𝐱 i = detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l)) incl one tm two := hx
  have hLB : letterBound 𝐖 tm ≤ letterBound 𝐖 (𝐱 i) := by
    rw [hxE]; unfold detachedE
    simp only [letterBound_comp, letterBound_tensor]; omega
  have hLC : leafCount (𝐱 i) = leafCount incl + 1 + leafCount one + leafCount tm + 2 +
      leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
      leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) := by
    rw [hxE]; unfold detachedE; simp only [leafCount]; omega
  have hsubdt : ∀ p, ((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
      (.disc dt .nil)).term 𝐊).sub ([Step.compR, Step.tens_l] ++ p) = (dt.term 𝐊).sub p := by
    intro p
    have : ((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
        (.disc dt .nil)).term 𝐊).sub [Step.compR, Step.tens_l] = some (dt.term 𝐊) := by
      simp [Disc.term, Body.term, Term.sub]
    rw [Term.sub_append _ _ _ _ this]
  have him : ∀ x : ℕ × ℕ, o + leafCount incl + 1 + leafCount one ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm →
      detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o x =
        (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) [] x).map (dimgPre [Step.compR, Step.tens_l]) := by
    intro x h1 h2
    rw [detNodeImg_tree Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega) (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega]
    rw [← detTreeImg_pre Cat r.program (rleg) i (Cat.side m) t 2 _ _ [Step.compR, Step.tens_l] [] x, List.append_nil]
  have hsubset : ∀ e ∈ detSubEntries Cat r tm dt (o + leafCount incl + 1 + leafCount one)
      (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
        (Record.gapPlan Cat K r) []),
      e ∈ (Record.detEntries Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o).filterMap (stripE [Step.compR, Step.tens_l]) := by
    intro e he'
    have hu := detSubEntries_under (Cat := Cat) (r := r) (tm := 𝐱 i) (oT := o)
      (im := detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o)
      [Step.compR, Step.tens_l] (by omega) (by omega) hLB him hsubdt e he'
    obtain ⟨e0, he0, k1, k2, k3⟩ := hu
    have he0' : e0 ∈ Record.detEntries Cat K r i t m l _ o := he0
    have hn0 := detEntries_pos_nil he0'
    have hn := detSubEntries_pos_nil he'
    have hs := mem_stripE (pre := [Step.compR, Step.tens_l]) (p := e.2.2.1) he0' hn0
      (by rw [hn0, hn] at k1; simpa using k1)
    have : e = (([] : List Step), e0.2.1, (e.2.2.1, e0.2.2.2)) := by
      rw [k2, k3, ← hn]
    rw [this]; exact hs
  obtain ⟨E'', hdt'', hE''⟩ := DiscInsE.sub hsubset hdtH
  have hlinkT : Record.DetSubLink Cat K r leg cands ext Δr dt
      (detSubEntries Cat r tm dt (o + leafCount incl + 1 + leafCount one)
        (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) [])) (Pth ++ Wp ++ [Step.compR, Step.tens_l]) Fdt τ E'' :=
    ⟨(hfam.trans' (EndWrap.famDiscAt hwr)).trans' (.bodyL (.disc .self)), hdt'', fun e he' => hroot' e (hE'' e he')⟩
  have hinv := htree (Cat.side m) 2 (o + leafCount incl + 1 + leafCount one) (Record.gapPlan Cat K r) tm jt dt jt
    htm hdt
  -- the places of the tree
  have hT' : PosAtL 𝐎 1 (Record.plusD Cat K r) (detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l))
      incl one tm two) o iT vbT lT := hxE ▸ hT
  unfold detachedE at hT'
  have hTt := hT'.compR.compL.tens_r.tens_l.compR
  have hDt := hG.compR.tens_l
  rw [← hbT] at hDt
  have hoB : 𝐎 (.identity (Cat.colourPort r.program (Cat.side m) false)) = 1 :=
    outPC_colW hσc (by rw [(identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).2]; exact colW_single _ _)
  have hoE : 𝐎 (flatten Cat r.program (.ident [])) = 1 := by
    show wordPerm T.σ (outLettersC P.X 𝐖 (Cat.idPorts r.program [])) = 1
    rw [(rot_idPorts_letters (Cat := Cat) (ws := r.program) []).2]
    simp [PlusCatalogue.pws]
  have e1 : permLift (1 : H) lT = lT := by simp [permLift]
  rw [hoB, e1] at hTt
  rw [hoE, e1] at hDt
  obtain ⟨hsI, hsO, hsT, htwoT, htwoD⟩ := hplace iT vbT lT hT Pth F σ E' hlink iD vbD lT hD
  have hNTP : nVars (detTopE Cat r.program (Cat.side m) incl one two) = nVars incl + nVars one + nVars two := by
    unfold detTopE
    simp only [detNVars_comp, detNVars_tensor, detNVars_identity, detNVars_cup]; omega
  obtain ⟨hJ, hoJ⟩ := hinv.2 _ _ _ hTt _ _ _ _ hlinkT _ _ _ hDt rfl (by
    rw [hNTP]; simpa [nVars, Nat.add_assoc, CExpr.varKinds] using hsT)
  rw [hbT] at hJ
  -- the letter map at the letters of the node
  have hBnd : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount (𝐱 i) → x.2 < letterBound 𝐖 (𝐱 i) :=
    fun x hu h1 h2 => (leafLet_of_node hT.posAt hUl hu h1 h2).bound
  have hatTop : isAtomB (((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one
      two))) (.disc dt .nil)).term 𝐊).sub [Step.compL]) = true := by
    simp [Disc.term, Term.sub, isAtomB]
  have hlmC : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount incl + 1 + leafCount one →
      𝐌 x = (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + (x.1 - o), x.2) := by
    intro x hu h1 h2
    have himg : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o x = some ([Step.compL], x.1 - o, x.2) := by
      unfold Record.detImgAt
      rw [detNodeImg_top Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm h1 (by omega)]
      simp only [Option.filter, hatTop, if_true]
    rw [hlmTop x _ _ h1 (by rw [hLC]; omega) (hBnd x hu h1 (by rw [hLC]; omega)) himg, hbL]
  have hlm2 : ∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two →
      𝐌 x = (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount incl + leafCount one + 4 + (x.1 - (o + leafCount incl + 1 +
        leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))))), x.2) := by
    intro x hu h1 h2
    have himg : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o x = some ([Step.compL], (Cat.wl m).length + 13 +
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))))), x.2) := by
      unfold Record.detImgAt
      rw [detNodeImg_two Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega) (by omega)]
      simp only [Option.filter, hatTop, if_true, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
      omega
    rw [hlmTop x _ _ (by omega) (by rw [hLC]; omega) (hBnd x hu (by omega) (by rw [hLC]; omega)) himg, hbL]
    simp only [Prod.mk.injEq, and_true]
    omega
  have hfront : ∀ (y : ℕ × ℕ) (g : ℕ) (a : (ℕ × ℕ) × Bool),
      (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a →
      detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o y =
        detFrontImg Cat r.program (rleg) i (Cat.side m) t (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) g →
      o ≤ y.1 → y.1 < o + leafCount (𝐱 i) → y.2 < letterBound 𝐖 (𝐱 i) → 𝐌 y = 𝐌 a.1 := by
    intro y g a ha hy h1 h2 h3
    obtain ⟨dI, hdI⟩ := htot _ g a ha
    obtain ⟨p, at0, hp, hat⟩ := detTreeImg_atom Cat r.program (rleg) leg i (Cat.side m) t 2 2 _
      (Record.gapPlan Cat K r) [] dt jt hdt a.1 dI hdI
    simp only [List.nil_append] at hp
    have hT2 : detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
        (Record.gapPlan Cat K r) [Step.compR, Step.tens_l] a.1 = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      rw [show [Step.compR, Step.tens_l] = [Step.compR, Step.tens_l] ++ ([] : List Step) from rfl,
        detTreeImg_pre Cat r.program (rleg) i (Cat.side m) t 2 _ _ [Step.compR, Step.tens_l] [] a.1, hdI]
      simp [dimgPre, hp]
    have hflt : ∀ z, detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l))
        o z = some ([Step.compR, Step.tens_l] ++ p, dI.2) →
        Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
          (Cat.wl m) incl one two))) (.disc dt .nil)) o z = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      intro z hz
      unfold Record.detImgAt
      rw [hz]
      have hA : isAtomB (((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl
          one two))) (.disc dt .nil)).term 𝐊).sub ([Step.compR, Step.tens_l] ++ p)) = true := by
        rw [hsubdt, hat]; rfl
      simp only [Option.filter, hA, if_true]
    have hyI : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o y = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      apply hflt
      rw [hy]
      unfold detFrontImg
      rw [htm]
      simp [ha, hT2]
    have hla := leafLet_runTgt 𝐖 tm _ a.1 (List.mem_map.mpr ⟨a, List.mem_of_getElem? ha, rfl⟩)
    obtain ⟨ha1, ha2⟩ := hla.range
    have haI : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o a.1 = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      apply hflt
      rw [him a.1 ha1 ha2, hdI]
      simp [dimgPre, hp]
    rw [hlmTree y p dI.2.1 dI.2.2 h1 h2 h3 hyI,
      hlmTree a.1 p dI.2.1 dI.2.2 (by omega) (by rw [hLC]; omega) (by have := hla.bound; omega) haI]
  have hlmCL : ∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) →
      ∃ g, crossLeftIdx Cat r.program (Cat.side m) false (Cat.ports r.program (dualItems l)).reverse
          (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) x = some g ∧
        𝐌 x = 𝐌 ((((runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]?).map fun a => a.1).getD (0, 0)) := by
    intro x hu h1 h2
    obtain ⟨g, a, hg, ha⟩ := hCLf x hu h1 h2
    refine ⟨g, hg, ?_⟩
    rw [ha]
    simp only [Option.map_some, Option.getD_some]
    refine hfront x g a ha ?_ (by omega) (by rw [hLC]; omega) (hBnd x hu (by omega) (by rw [hLC]; omega))
    rw [detNodeImg_cl Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega) (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega, hg]
    rfl
  have hlmIY : ∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
        leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) →
      ∃ g, identsLetter (portLens 𝐖 (Cat.ports r.program (dualItems l)))
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
            leafCount two)) x.2 = some g ∧
        𝐌 x = 𝐌 ((((runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]?).map fun a => a.1).getD (0, 0)) := by
    intro x hu h1 h2
    obtain ⟨g, a, hg, ha⟩ := hIYf x hu h1 h2
    refine ⟨g, hg, ?_⟩
    rw [ha]
    simp only [Option.map_some, Option.getD_some]
    refine hfront x g a ha ?_ (by omega) (by rw [hLC]; omega) (hBnd x hu (by omega) (by rw [hLC]; omega))
    rw [detNodeImg_iy Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega]
    rw [show x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
      leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + 5) =
      x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two)
      by omega, hg]
    rfl
  -- the shapes of the local tensors
  have hshape : ∀ {j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} {e : CExpr P.R.signature},
      Cat.occAt r.program (rleg) i j k u v = some e → ∀ f, selAfterOcc f e = false := by
    intro j k u v e he' f
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at he'
    obtain ⟨k', -, rfl⟩ := he'
    cases f <;> rfl
  -- the permutations of the outputs
  have hoA : 𝐎 (.identity (Cat.colourPort r.program (Cat.side m) true)) = 1 :=
    outPC_colW hσc (by rw [(identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).2]; exact colW_single _ _)
  have hiA : 𝐈 (.identity (Cat.colourPort r.program (Cat.side m) true)) =
      𝐎 (.identity (Cat.colourPort r.program (Cat.side m) true)) := by
    simp only [inPC, outPC, (identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).1,
      (identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).2]
  have hoTP : 𝐎 (detTopE Cat r.program (Cat.side m) incl one two) = 1 := by
    unfold detTopE
    simp only [outPC_comp, outPC_tensor, hoA, hoB, hoT2, one_mul, mul_one]
  have hoFD : 𝐎 (.tensor (𝐅 Fdt) (flatten Cat r.program (.ident []))) = 𝐎 tm := by
    rw [outPC_tensor, hoE, one_mul, hoJ]
  have hoR : 𝐎 (.comp (.tensor (.identity (Cat.colourPort r.program (Cat.side m) true))
      (.tensor (.comp one tm) (.identity (Cat.colourPort r.program (Cat.side m) false))))
      (.comp (.tensor (.identity (Cat.colourPort r.program (Cat.side m) true))
        (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))))
        (.tensor two (Cat.idPorts r.program (Cat.ports r.program (dualItems l)))))) = 𝐎 tm := by
    simp only [outPC_comp, outPC_tensor, hoT2, mul_one, hoTm]
  have hE0t : ∀ o', runTgt 𝐖 (flatten Cat r.program (.ident [])) o' = [] := by
    intro o'
    show runTgt 𝐖 (Cat.idPorts r.program []) o' = []
    simp [PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr]
  have hsim := nodeSimS_detTop (T := T) (code := code) (act := act) (inProgram := 𝐈) (outP := 𝐎) (X := P.X)
    (lm := 𝐌) (U := U) (yT := yT) (yD := yD) (σ := τ) hact hone hactMul (Cat.colourLetter_mem _ _)
    (Cat.colourLetter_mem _ _) hps (hxE ▸ hT).posAt hG hJ honeS htwoS htwoT0 hE0t hbI hbO hb2
    (hshape hI) (hshape hO) (hshape h2) hinclS hlmC hlm2 hlmCL hlmIY
    (fun k a ha => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      simp [ha'])
    hUa hnoA hnoB hnoA2 hnoO hiA hoB rfl hoE rfl
    (by simp only [outPC_comp, outPC_tensor, hoA, hoB, hoT2, one_mul, mul_one, hoTm])
    (by simp only [outPC_comp, outPC_tensor, hoI, hoA, hoB, hoT2, one_mul, mul_one])
    (by simp only [outPC_comp, outPC_tensor, hoA, hoB, hoO, hoT2, one_mul, mul_one])
    (by rw [hoO, hoTP, hoFD])
    (by rw [hoI, hoTP, hoFD, hoR])
    ⟨hsI, hsO⟩ htwoT htwoD
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hsim)
  obtain ⟨Δ1, hΔ1, -, hins, -⟩ := hlink
  rw [hΔ0, Option.some.injEq] at hΔ1
  subst hΔ1
  obtain ⟨hlen, hin, hout⟩ := hnode _ hΔ0
  have hbF := BendsListed.of_targets Cat (t := F.term 𝐊) (fun x hx => (hdF.1 x hx).2.2)
  have hag := hins.toAt.forget.agree (code := code) hact hone hσ hbF
  rw [hxE] at hlen hin hout ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hστ k ?_).symm, hin.trans hag.input, hout.trans hag.output⟩
  simp only [Disc.front, Body.front, List.append_nil] at hlen
  omega

/-- **The construction entries of a detached tree are its disc entries under `[tens_l]`.** -/
theorem Record.letterEs'_detached_body {i o : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w))
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub) :
    (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1 := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']
  rw [hE]
  unfold Record.detachedLetterEs
  rw [he]
  split
  · split <;> rfl
  · rfl

/-- **The invariant of a detached tree** (its disc, its construction of the one disc, no local tensor in its port),
from the facts of the node and the invariant of its tree. -/
theorem Record.nodeInv_detached_of {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hnode : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
      inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (htree : ∀ s j oT G, Record.DetSubInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr
      i s t j oT G)
    (hfacts : Record.DetNodeFacts Cat K r leg cands ext T code act U yT yD Δr i o) :
    Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr i o := by
  have hinv := Record.nodeInvDisc_detached_of hw he hact hone hactMul hσ hσc hvr hdr hleg hE hext hap hmap1 hUl hnode
    htree hfacts
  rcases hΔ : (Record.partsAt' Cat leg cands K r i).disc with _ | Δ
  · exact Record.nodeInv_of_none (by
      rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ ⊢
      split at hΔ
      · split at hΔ
        · cases hΔ
        · rfl
      · rfl)
  have hP : Record.partsAt' Cat leg cands K r i = discParts Δ := by
    rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ ⊢
    split at hΔ
    · split at hΔ
      · simp only [discParts, Option.some.injEq] at hΔ; rw [hΔ]
      · cases hΔ
    · cases hΔ
  exact Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T)
    (Record.hconv_discParts hP (Record.letterEs'_detached_body he hE)) hinv

end SymPlGH.Paper.Section14Record
