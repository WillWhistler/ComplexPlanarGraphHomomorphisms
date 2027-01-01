module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintSite
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintShare

/-!
# Chains inside a hole holding a detached node (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

Let a hole of the first filling of a matched context hold the expansion of a detached node of `D⁺` (`detachedPlusE`)
and the hole of the second filling its island core, the tree `tm` of the node and the enlarged tree `body` of the core
having their strips matched and the tuples matched on their island sites. The private colours of the target of the
second hole satisfy the target equations of the tree (`treeEqs_hole`), so the node is coloured with the private colours
of the boundary letters of the second hole moved by the sites (`paintOK_detachedPlusE`), and every chain of the first
filling inside the hole between two boundary letters is a chain with share steps of the second filling between the
corresponding letters with the same move up to the moves by the sites (`hseg_detached_hole`, the hypothesis `hseg` of
`letterChain_splice` at the hole).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Hole

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

/-- **The colours entering the source of a hole**: the private colour of the letter at the place `j` of the source of
the second site pulled back along the move of the second site, the empty colour past its end. -/
def holeColoursSrc (T : LiftedLetters RT Q.R.letters H) (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (sm : Fin Q.R.letters → Bool) (X' : CompressedExpansion Q.R.signature) (ws' : WordProgram)
    (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
    (passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    (c' : CExpr Q.R.signature) (y' : List (Fin d)) (e' : CExpr Q.R.signature) (oE' : ℕ) (ρE : H) (vbE' : ℕ)
    (j : ℕ) : SiteColour :=
  match holeBnd ws' e' oE' true j with
  | some x' => SiteColour.push (holeCorr T code act X' ws' ρE e' vbE' y' true j)⁻¹
      (privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1 c' y' x')
  | none => SiteColour.bot

set_option hygiene false in
local notation "𝐰" => Cat.plusProgram ws₀

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' (Cat.plusProgram ws₀) ws' letterCup letterCup' tabF tabF'
    y y' t t' K 0 0 0 0 1 σ)

include hlo hM in
/-- **Chains inside a hole holding a detached node between two boundary letters** are chains with share steps of
the second filling between the corresponding letters, with the same move up to the moves by the sites (Lemma
14.47; the hypothesis `hseg` of `letterChain_splice` at the hole). -/
theorem hseg_detached_hole (hactOne : ∀ t, act t 1 = 1) (s : Bool) {incl one tm two : CExpr Q.R.signature}
    {Ys : List (ℕ × Bool)} {pe pN : ℕ × Bool} {rd body : CExpr Q.R.signature} (I : IslandPorts Q.R.signature)
    (fc : Fin Q.R.signature.coupons → Bool) (c₁ : Fin d) (stripL : ℕ → Bool) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X 𝐰 K 0 0 1 0 0 (detachedPlusE Cat ws₀ s incl one tm two Ys)
      (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
      vbE vbE' ρE oE oE')
    (hincl : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour),
      PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y (fun _ _ => True) ρ' incl vb' o' S' Tg')
    (hone : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour),
      PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y (fun _ _ => True) ρ' one vb' o' S' Tg')
    (htwo : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour),
      PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y (fun _ _ => True) ρ' two vb' o' S' Tg')
    (htmP : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), CrossOK Cat ws₀ (outPC T X 𝐰) 𝐰 s tm ρ' →
      TreeEqs Cat ws₀ T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 y s tm ρ' vb' Tg' →
      PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y (fun _ _ => True) ρ' tm vb' o' S' Tg')
    (hok : ∀ ρ' : H, CrossOK Cat ws₀ (outPC T X 𝐰) 𝐰 s tm ρ')
    (hcp : CupPair Cat ws₀ (ws := 𝐰) (outP := outPC T X 𝐰) s tm)
    (hcolT : (portWordAt 𝐰 (Cat.colourPort ws₀ s true)).length = 1)
    (hcolF : (portWordAt 𝐰 (Cat.colourPort ws₀ s false)).length = 1)
    (hemp : (portWordAt 𝐰 (Cat.emptyAddr ws₀, false)).length = 0)
    (hYs : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := 𝐰) s false Ys.reverse)
    (htwoS : inLen 𝐰 two = 2) (htwoT : ∀ o, runTgt 𝐰 two o = [])
    (htmT : ∀ o, (runTgt 𝐰 tm o).length = portsLenW 𝐰 Ys)
    (hcol : outPC T X 𝐰 (.identity (Cat.colourPort ws₀ s false)) = 1) (hempP : portWordAt ws' pe = [])
    (hSP : StripPart Cat T code act X X' 𝐰 ws' ws₀ fc c₁ I stripL s tm body)
    (hval : ValidT fc c₁ tm body ((y.drop (vbE + (nVars incl + nVars one))).take (nVars tm))
      ((y'.drop (vbE' + nVars rd)).take (nVars body)))
    {G : GTree} (hbody : islandBody I G 0 = some body) (hDp : stripL I.labDp = false)
    (hDl : ∀ Z, stripL (I.labDl Z) = false) (hSl : ∀ Y, stripL (I.labSl Y) = true)
    (hplace : ∀ {k' : ℕ} {Y : Word} {c₀ : GTree}, StripIn G 0 k' Y c₀ →
      (portWordAt ws' (I.wp (k' + 2))).length = 2 * (portWordAt ws' (I.wp k')).length +
        (portWordAt ws' I.leg).length)
    (htypB : LetTyped X' ws' body)
    (hstripT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool), (p, CExpr.table l s₁ t₁) ∈ leavesFrom K.fillR 0 → stripL l = true →
      tabTurns' l s₁ t₁ = privStripTurns ws' s₁ t₁ ∧ ∀ q (hq : q < (portWordAt ws' t₁).length),
        (q < ((portWordAt ws' t₁).length - (portWordAt ws' s₁).length) / 2 ∨
          ((portWordAt ws' t₁).length - (portWordAt ws' s₁).length) / 2 + (portWordAt ws' s₁).length ≤ q) →
        sm (X'.letterOf ((portWordAt ws' t₁)[q]'hq)) = false) :
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (st : List (FlowStep × Bool)),
      holeBnd 𝐰 (detachedPlusE Cat ws₀ s incl one tm two Ys) oE bu ju = some u →
      holeBnd 𝐰 (detachedPlusE Cat ws₀ s incl one tm two Ys) oE bv jv = some v →
      holeBnd ws' (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root)
        (.comp (.table I.labCu I.root I.leg) body)))) oE' bu ju = some u' →
      holeBnd ws' (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root)
        (.comp (.table I.labCu I.root I.leg) body)))) oE' bv jv = some v' →
      LetterChainIn (ws := 𝐰) (passes := plusPasses 𝐰)
        (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount (detachedPlusE Cat ws₀ s incl one tm two Ys)) K.fillL u st v →
      ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
        (holeCorr T code act X' ws' ρE (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root)
            (.comp (.table I.labCu I.root I.leg) body)))) vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' *
          holeCorr T code act X' ws' ρE (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root)
            (.comp (.table I.labCu I.root I.leg) body)))) vbE' y' bu ju =
        (holeCorr T code act X 𝐰 ρE (detachedPlusE Cat ws₀ s incl one tm two Ys) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 1 K.fillL y st *
          holeCorr T code act X 𝐰 ρE (detachedPlusE Cat ws₀ s incl one tm two Ys) vbE y bu ju := by
  set e := detachedPlusE Cat ws₀ s incl one tm two Ys with he
  set e' : CExpr Q.R.signature :=
    .tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))
    with he'
  -- the tree in the node and the enlarged tree in the island core, at the right lift of the hole
  have hTm : ∃ iT, PosAtL (outPC T X 𝐰) ρE e tm (leafCount incl + 1 + leafCount one) iT
      (nVars incl + nVars one) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X 𝐰) (ρ := ρE) (c := e)).compR).compL).tens_r).tens_l.compR
    rw [hcol] at h
    simp only [permLift, inv_one, one_mul] at h
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iT, hTm⟩ := hTm
  have hBd : ∃ iB, PosAtL (outPC T X' ws') ρE e' body (1 + leafCount rd + 1 + 1) iB (nVars rd) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X' ws') (ρ := ρE) (c := e')).tens_r).compR).compR).compR
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iB, hBd⟩ := hBd
  have hP : ∀ q, holeBnd ws' e' oE' false q =
      ((runTgt ws' body (oE' + (1 + leafCount rd + 1 + 1)))[q]?).map Prod.fst := by
    intro q
    simp only [he', holeBnd, runTgt, lettersAt, hempP, List.length_nil, List.range_zero, List.map_nil,
      List.nil_append]
    congr 3
    simp only [leafCount]
    omega
  -- the holes in the two fillings
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM
    (PosAtL.refl (outP := outPC T X 𝐰) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  -- the strip tables share their turn coordinates
  have hglob : ∀ x ∈ leavesFrom body 0, (oE' + (1 + leafCount rd + 1 + 1) + x.1, x.2) ∈ leavesFrom K.fillR 0 := by
    intro x hx
    refine leavesFrom_posAt (hE'.trans hBd).posAt _ ?_
    rw [leavesFrom_offShift body 0 _]
    exact List.mem_map.mpr ⟨x, hx, by simp [Nat.add_comm]⟩
  have hsh := strip_share (I := I) (letterCup := letterCup') (sm := sm) (tabTurns := tabTurns')
    (outP := outPC T X' ws') hbody hDp hDl hSl hplace htypB hglob hstripT (ρT := ρE)
  -- the private colours of the target satisfy the target equations of the tree
  have heq := treeEqs_hole Cat hlo hM hactOne hH fc c₁ I stripL s hTm hBd hSP hcp (hok ρE) hP hval hsh
    (passes' := passes')
  -- the colouring of the node
  have hcolL : permLift (outPC T X 𝐰 (.identity (Cat.colourPort ws₀ s false))) ρE = ρE := by
    rw [hcol]; simp only [permLift, inv_one, one_mul]
  have hpaint := paintOK_detachedPlusE (Cat := Cat) (ws₀ := ws₀) (T := T) (code := code) (inProgram := inPC T X 𝐰)
    (outP := outPC T X 𝐰) (X := X) (y := y) hactOne s incl one tm two Ys hcolT hcolF hemp hYs htwoS htwoT htmT ρE vbE oE
    (holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false)
    hincl hone htwo (fun S' => by
      rw [hcolL]
      refine htmP ρE _ _ S' _ (hok ρE) ?_
      have : vbE + nVars incl + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) + nVars one =
          vbE + (nVars incl + nVars one) := by simp [nVars, CExpr.varKinds]; omega
      rw [this]
      exact heq)
    (holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE')
  obtain ⟨F, ⟨hFt, hFs, hFi⟩, -⟩ := hpaint
  refine hseg_of_colour F (fun b j => holeCorr T code act X 𝐰 ρE e vbE y b j)
    (fun b j => holeCorr T code act X' ws' ρE e' vbE' y' b j) hE hFi (fun b j x x' hx hx' => ?_)
  cases b with
  | false =>
      rw [hFt j x (by simpa [holeBnd] using hx), holeColours_of hx']
      simp only [holeCorr_false, inv_one, mul_one, SiteColour.push_one]
  | true =>
      rw [hFs j x (by simpa [holeBnd] using hx)]
      simp only [holeColoursSrc, hx', holeCorr_true]
      rw [SiteColour.push_push]

end Hole

end SymPlGH.Paper.Section14Record
