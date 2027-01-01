module

public import SymPlGH.Paper.Section14PlusCrossWrapChiRotW

/-!
# The law of the typed crossings of a crossing wrap of `D⁺` by a string, for both kinds (Lemma 14.51)

A crossing wrap of `D⁺` is of one of two kinds (`PlusCrossChiShape`): a string crossing the branch of a subtree
(`chiTerm`) or a wrap of a rotation (`rotChi`). For both, when the labels of the crossings in the gate labels read the
numbers `ns` of the positions of the string (`CrossLayerReads`), the typed crossings carry the slots `some ∘ ns` of the
string to `some ∘ ns` and factor (`PlusGateChi`): `plusGateChi_rotChi` for a wrap of a rotation, and
`plusGateChi_of_shape` for a crossing wrap of either kind.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex
local notation "𝐡𝐝" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 16000000 in
/-- **The law of the typed crossings of a wrap of a rotation** (Lemma 14.51, `PlusGateChi` at `rotChi` of one port `q`
whose string `x :: X'` consists of old letters): for the expansion `chiE₀` of the crossings, its readers replaced at
coordinates `Q` agreeing with the kinds by those of the colour letters, the port word being the colour wires of the two
sides, when the labels of the crossings in the gate labels `μP` read the numbers `ns` of the positions of the string
(`CrossLayerReads`), the typed crossings carry the slots `some ∘ ns` of the string to `some ∘ ns` and factor. -/
theorem plusGateChi_rotChi (ρ : Equiv.Perm (ClassVariant D DL DR C)) (oR oL : Option (RotSide (plusDataAt X R ex)))
    (qp : ℕ × Bool) (hqp : qp.1 < Cat.n1 ws) (x : Letter) (X' : List Letter)
    (hpw : portWordAt (Cat.plusProgram ws) qp = x :: X') (P : Fin (plusRD X R ex).letters → Bool)
    (hside : ∀ sp : RotSide (plusDataAt X R ex), (oR = some sp ∨ oL = some sp) →
      Cat.colourLetter sp.side false = colourAt X R sp.side false ∧
      P (plusLo X R ex (Cat.colourLetter sp.side false)) = true ∧
      P (plusLo X R ex (Cat.colourLetter sp.side true)) = true ∧
      (∃ E₁ : OExpr (plusRD X R ex).signature
          ((WordNode.dualWord (x :: X') ++ [Cat.colourLetter sp.side false]).map (plusLo X R ex))
          ((Cat.colourLetter sp.side false :: WordNode.dualWord (x :: X')).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel (WordNode.dualWord (x :: X') ++ [Cat.colourLetter sp.side false])
          (Cat.colourLetter sp.side false :: WordNode.dualWord (x :: X')) = some E₁) ∧
      (∃ E₂ : OExpr (plusRD X R ex).signature (((x :: X') ++ [Cat.colourLetter sp.side false]).map (plusLo X R ex))
          ((Cat.colourLetter sp.side false :: (x :: X')).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel ((x :: X') ++ [Cat.colourLetter sp.side false])
          (Cat.colourLetter sp.side false :: (x :: X')) = some E₂))
    (hZo : ∀ y ∈ x :: X', y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    (hPZ : ∀ a ∈ ((x :: X') ++ WordNode.dualWord (x :: X')).map (plusLo X R ex), P a = false)
    {wP u Cw : List (Fin (plusRD X R ex).letters)}
    (hwP : wP.length = (rotSideColours Cat oR).length + (rotSideColours Cat oL).length)
    (eP : OExpr (plusRD X R ex).signature wP wP) (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ bandLeftW (plusLo X R ex) (x :: X'))
      (bandLeftW (plusLo X R ex) (x :: X') ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (rotChi Cat ws oR oL qp)) =
      some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀)
    (h₁ : (wP ++ bandLeftW (plusLo X R ex) (x :: X')) ++
      bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW (plusLo X R ex) (x :: X') ++ u) ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') =
      [plusLo X R ex x] ++ ((bandLeftW (plusLo X R ex) X' ++
        (u ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) X')) ++ [plusLo X R ex (dualLetter x)]))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) (ns : ℕ → ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X')))
          (dropReads Q chiE₀) h₁)))
    (hreads : CrossLayerReads (x :: X').length ns (dropReads Q chiE₀)
      (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.2).2.1) :
    PlusGateChi X R ex ρ x X' eP cupE (dropReads Q chiE₀) h₁ hQ hchi (fun k => some (ns k)) (fun k => some (ns k))
      μP :=
  plusGateChi_of_law X R ex ρ x X' eP cupE (dropReads Q chiE₀) h₁ hQ hchi ns
    (plusRotChiW_crossXFac X R ex Cat ws oR oL qp hqp (x :: X') hpw P hside hZo hx hx' hPZ hwP chiE₀ hχ Q hK
      _ hchi ns) μP hreads

set_option maxHeartbeats 16000000 in
/-- **The law of the typed crossings of a crossing wrap of `D⁺` by a string** (Lemma 14.51, `PlusGateChi`, both kinds
of `PlusCrossChiShape`): the port `port`, the crossings `chi` and the string `x :: X'` of old letters being of the shape
of a crossing wrap, the port identity and the crossings expanding to `eP` and `chiE₀`, the colour letters of the sides
being the colours of the route with their table entries, and `P` replacing the readers of the colour letters and
keeping those of the string and its dual, when the labels of the crossings in the gate labels `μP` read the numbers
`ns` of the positions of the string (`CrossLayerReads`), the typed crossings carry the slots `some ∘ ns` of the string
to `some ∘ ns` and factor. -/
theorem plusGateChi_of_shape (ρ : Equiv.Perm (ClassVariant D DL DR C)) (port : Word)
    (chi : Term Letter (Section14Composite.Piece (plusDataAt X R ex))) (x : Letter) (X' : List Letter)
    (hshape : PlusCrossChiShape Cat ws port chi (x :: X'))
    (hq : ∀ q : ℕ × Bool, Cat.pws ws [q] = x :: X' → q.1 < Cat.n1 ws) (P : Fin (plusRD X R ex).letters → Bool)
    (hcol : ∀ s : Bool, Cat.colourLetter s false = colourAt X R s false ∧
      P (plusLo X R ex (Cat.colourLetter s false)) = true ∧
      P (plusLo X R ex (Cat.colourLetter s true)) = true ∧
      (∃ E₁ : OExpr (plusRD X R ex).signature
          ((WordNode.dualWord (x :: X') ++ [Cat.colourLetter s false]).map (plusLo X R ex))
          ((Cat.colourLetter s false :: WordNode.dualWord (x :: X')).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel (WordNode.dualWord (x :: X') ++ [Cat.colourLetter s false])
          (Cat.colourLetter s false :: WordNode.dualWord (x :: X')) = some E₁) ∧
      (∃ E₂ : OExpr (plusRD X R ex).signature (((x :: X') ++ [Cat.colourLetter s false]).map (plusLo X R ex))
          ((Cat.colourLetter s false :: (x :: X')).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel ((x :: X') ++ [Cat.colourLetter s false])
          (Cat.colourLetter s false :: (x :: X')) = some E₂))
    (hZo : ∀ y ∈ x :: X', y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    (hPZ : ∀ a ∈ ((x :: X') ++ WordNode.dualWord (x :: X')).map (plusLo X R ex), P a = false)
    {wP u Cw : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP)
    (hP : ∃ pP, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port)) = some (⟨_, _, eP⟩, pP))
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ bandLeftW (plusLo X R ex) (x :: X'))
      (bandLeftW (plusLo X R ex) (x :: X') ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws chi) = some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀)
    (h₁ : (wP ++ bandLeftW (plusLo X R ex) (x :: X')) ++
      bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW (plusLo X R ex) (x :: X') ++ u) ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') =
      [plusLo X R ex x] ++ ((bandLeftW (plusLo X R ex) X' ++
        (u ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) X')) ++ [plusLo X R ex (dualLetter x)]))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) (ns : ℕ → ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X')))
          (dropReads Q chiE₀) h₁)))
    (hreads : CrossLayerReads (x :: X').length ns (dropReads Q chiE₀)
      (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.2).2.1) :
    PlusGateChi X R ex ρ x X' eP cupE (dropReads Q chiE₀) h₁ hQ hchi (fun k => some (ns k)) (fun k => some (ns k))
      μP := by
  rcases hshape with ⟨s, q, hp, hc, hY⟩ | ⟨oR, oL, q, hp, hc, hY⟩
  · subst hc
    have hpw : portWordAt (Cat.plusProgram ws) q = x :: X' := by simpa [PlusCatalogue.pws] using hY
    obtain ⟨hcF, hPA, hPA', ⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩⟩ := hcol s
    exact plusGateChi_chiTerm X R ex Cat ws ρ s q (hq q hY) x X' hpw hcF hZo hx hx' hE₁ hE₂ P hPZ hPA hPA' eP cupE
      chiE₀ hχ Q hK h₁ hQ hchi ns μP hreads
  · subst hc
    have hpw : portWordAt (Cat.plusProgram ws) q = x :: X' := by simpa [PlusCatalogue.pws] using hY
    have hlist : ∀ a ∈ port, a ∈ Cat.letters := by
      intro a ha
      rw [hp] at ha
      rcases List.mem_append.mp ha with ha | ha
      · cases oR with
        | none => exact absurd ha List.not_mem_nil
        | some sp =>
          simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact colourLetter_mem_letters Cat sp.side true
          · exact colourLetter_mem_letters Cat sp.side false
      · cases oL with
        | none => exact absurd ha List.not_mem_nil
        | some sp =>
          simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact colourLetter_mem_letters Cat sp.side true
          · exact colourLetter_mem_letters Cat sp.side false
    obtain ⟨pP, hP'⟩ := hP
    have e := (Prod.mk.inj (Option.some.inj (hP'.symm.trans (plus_idPorts_expand X R ex Cat ws port hlist)))).1
    have hwP : wP.length = (rotSideColours Cat oR).length + (rotSideColours Cat oL).length := by
      have e' : wP = port.map (plusLo X R ex) := congrArg Sigma.fst e
      rw [e', List.length_map, hp, List.length_append]
    exact plusGateChi_rotChi X R ex Cat ws ρ oR oL q (hq q hY) x X' hpw P
      (fun sp _ => hcol sp.side) hZo hx hx' hPZ hwP eP cupE chiE₀ hχ Q hK h₁ hQ hchi ns μP hreads

end SymPlGH.Paper.Section14Record
