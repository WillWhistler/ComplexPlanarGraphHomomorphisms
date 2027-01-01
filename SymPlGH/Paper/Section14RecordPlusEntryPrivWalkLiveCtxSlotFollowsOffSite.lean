module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollows
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsFrame
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsCarrier
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCorr
/-!
# A turn coordinate carried by a letter of a common subterm reaches its slot letter (Section 14.10,
Lemma 14.47; Lemma 14.37)

At a context matched along the public flow whose common subterms have data related at their values and labels
(`ValRel`, `LabRel`), a reference datum of the second filling at a turn coordinate carried by a letter of a common
subterm is the mapped datum of a public coordinate (`turnLetters_ctx_rev`, `turnDataL_ctx`): it has the public value,
the second coordinate of the public label, and as its variable the private variable of the public one. When the public
coordinate is reached from a typed letter of the reader of the start variable of its label by a bijection following its
value, ending at a typed letter of the public carrier, the private datum is reached in the same way: from a typed
letter of a reader of its private variable of the sort of the public start (`Follows.congr_sort`) to a typed letter of
the private carrier (`leafEntry_ctx`), whose sort is that of the read letter at the coordinate (`carrier_sort`), the
letter of the datum (`slotFollows_ctx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **Two data of turn slots with labels of the same second coordinate**: reference data whose labels have the same
second coordinate, or any explicit data. -/
def LabRel {L : ExactFieldPresentation} {RT : RecordDatum L} : SlotDatum RT → SlotDatum RT → Prop
  | .inl (_, tP), .inl (_, tQ) => tQ.2.1.2 = tP.2.1.2
  | _, _ => True

section OffSite

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {lo lo' : Letter → Fin R₀.letters} {tl tl' : Letter → H → Letter}
  {turns turns' : List (ℕ × DecoSel R₀ ℕ)} {lifts lifts' : List (List H)}
  {tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {K : SiteCtx R₀.signature}
include hact hmul

/-- **A reference datum at a turn coordinate carried by a letter of a common subterm is reached from a reader of its
variable by a bijection following its value, ending at the sort of its letter** (Lemma 14.47): at a context matched along the public flow, from the public coordinate it is mapped from, reached in this way
at the public start and the public carrier, the private readers of the private variables of the public start variables
having typed letters of the sorts of the public ones, and every typed letter of the private carrier the sort of the read
letter at the coordinate, which is the letter of the datum. Its label has the second coordinate `0` of the public label,
and its variable is the private variable of a variable of the first filling. -/
theorem slotFollows_ctx (hlo : X'.letterOf = X.letterOf) {σ : TSel R₀.readerCount}
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 1 σ)
    (htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 → tabTurns' l s t = tabTurns l s t)
    (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (hq0 : leafQ 0 = (1, 1)) (hp0 : leafP 0 = (1, 1))
    (Pq Pp : DecoProgram) (varOf : ℕ → ℕ)
    (hN : K.NodesRel T lo lo' tl tl' hreaders turns turns' lifts lifts' Pp Pq
      (fun a b => ValRel H Nq Np leafQ leafP Pq Pp varOf a b ∧ LabRel a b) 0 0 0 0)
    (hfL : ∀ e ∈ wordNodesFrom K.fillL 0 0, (nodeData T lo tl hreaders turns lifts Pp e).length =
      nTurns X ws letterCup e.2.2)
    (hfR : ∀ e ∈ wordNodesFrom K.fillR 0 0, (nodeData T lo' tl' hreaders turns' lifts' Pq e).length =
      nTurns X' ws' letterCup' e.2.2)
    (hTp : TurnsIn X ws letterCup tabTurns (fun _ => True) K.fillL 0 0)
    (hpub : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      ∃ (a'' : ℕ) (tP : DecoLetter) (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ),
        (turnDataL T lo tl hreaders turns lifts Pp K.fillL 0)[m₀]? = some (.inl (a'', tP)) ∧
        (x₀, tP.2.1.1) ∈ varLetters K.fillL 0 0 ∧ tP.2.1.2 = 0 ∧
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a ∧
        Follows φ (turnValue H τ (leafBase Np) Pp (turnDataL T lo tl hreaders turns lifts Pp K.fillL 0) leafP m₀)
          a a' ∧
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x a')
    (hstart : ∀ (x₀ : ℕ × ℕ) (v : ℕ) (a : Fin RT.letters), (x₀, v) ∈ varLetters K.fillL 0 0 →
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
      ∃ (x₁ : ℕ × ℕ) (a₁ : Fin RT.letters), (x₁, varOf v) ∈ varLetters K.fillR 0 0 ∧
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 x₁ a₁ ∧
        RT.letterSort a₁ = RT.letterSort a)
    (hσ' : ∀ x, T.σ (X'.letterOf (dualLetter x)) * T.σ (X'.letterOf x) = 1)
    (hdualL' : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X'.letterOf x) * l) (X'.letterOf (dualLetter x)) = RT.dual (T.lo l (X'.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hfitR : ∀ e ∈ leafInfo (outP := outPC T X' ws') 1 K.fillR 0,
      (nodeReadLetters T X' ws' e.2.2 e.2.1).length = nTurns X' ws' letterCup' e.2.1)
    (U' : ℕ × ℕ → Prop) (hTq : TurnsIn X' ws' letterCup' tabTurns' U' K.fillR 0 0) (loT : Letter → Fin RT.letters)
    {m : ℕ} {dl : ℕ × DecoLetter}
    (hdm : (turnDataL T lo' tl' hreaders turns' lifts' Pq K.fillR 0)[m]? = some (.inl dl))
    {x' : ℕ × ℕ} (hx' : K.OffAtR 0 x'.1) (hxm : (x', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hU : U' x')
    (hleaf : ∀ e ∈ leafInfo (outP := outPC T X' ws') 1 K.fillR 0, ∀ (i : ℕ) (b : Fin RT.letters),
      LeafTurn (R₀ := R₀) ws' tabTurns' e.1 e.2.1 x' i → (nodeReadLetters T X' ws' e.2.2 e.2.1)[i]? = some b →
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 x' b)
    (hZ : (nodeReadLetters T X' ws' 1 K.fillR)[m]? = some (loT dl.2.1)) :
    dl.2.2.1.2 = 0 ∧
      (∃ (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ), (x₀, dl.2.2.1.1) ∈ varLetters K.fillR 0 0 ∧
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 x₀ a ∧
        Follows φ (turnValue H τ (leafBase Nq) Pq (turnDataL T lo' tl' hreaders turns' lifts' Pq K.fillR 0) leafQ m)
          a a' ∧ RT.letterSort a' = RT.letterSort (loT dl.2.1)) ∧
      ∃ (u : ℕ) (x : ℕ × ℕ), (x, u) ∈ varLetters K.fillL 0 0 ∧ dl.2.2.1.1 = varOf u := by
  obtain ⟨x, m₀, hx, hm₀, rfl, hmm⟩ := turnLetters_ctx_rev K 0 0 0 0 (leavesOK_of_ctxMatch hM) htab x' m hx' hxm
  obtain ⟨a'', tP, x₀, a, a', φ, hdP, hv, hlab0, ha, hf, ha'⟩ := hpub x m₀ hx hm₀
  have hdP' : (turnDataL T lo tl hreaders turns lifts Pp K.fillL 0)[m₀ - 0]? = some (.inl (a'', tP)) := by
    simpa using hdP
  obtain ⟨b, hb, hab⟩ := turnDataL_ctx T lo lo' tl tl' hreaders turns turns' lifts lifts' Pp Pq
    (fun a b => ValRel H Nq Np leafQ leafP Pq Pp varOf a b ∧ LabRel a b) X X' ws ws' letterCup letterCup' tabTurns
    K 0 0 0 0 0 0 hN hfL hfR hTp x m₀ _ hx hm₀ hdP'
  rw [Nat.sub_zero, ← hmm, hdm] at hb
  cases hb
  obtain ⟨aQ, tQ⟩ := dl
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hl⟩ := hab
  change tQ.2.1.2 = tP.2.1.2 at hl
  have hval := turnValue_eq_of_leaves hact hmul Nq Np leafQ leafP hq0 hp0 Pq Pp _ _ hdm hdP h4 h2 h3 h1 h6
  obtain ⟨x₁, a₁, hv₁, ha₁, hs₁⟩ := hstart x₀ _ a hv ha
  have hx'' := leafEntry_ctx hlo hM hx ha'
  have hcar := carrier_sort T X' ws' letterCup' tabTurns' U' hσ' hdualL' hds 1 K.fillR hfitR hTq hxm hU hleaf hZ
    hx''
  refine ⟨by rw [hl]; exact hlab0, ⟨x₁, a₁, a', φ, ?_, ha₁, ?_, hcar⟩, tP.2.1.1, x₀, hv, h5⟩
  · rw [h5]; exact hv₁
  · exact slotFollows_congr hval.symm hf hs₁.symm

/-- **`slotFollows_ctx` at named fillings** of the context. -/
theorem slotFollows_ctx_at (hlo : X'.letterOf = X.letterOf) {σ : TSel R₀.readerCount} {c c' : CExpr R₀.signature}
    (hKL : K.fillL = c) (hKR : K.fillR = c')
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 1 σ)
    (htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 → tabTurns' l s t = tabTurns l s t)
    (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (hq0 : leafQ 0 = (1, 1)) (hp0 : leafP 0 = (1, 1))
    (Pq Pp : DecoProgram) (varOf : ℕ → ℕ)
    (hN : K.NodesRel T lo lo' tl tl' hreaders turns turns' lifts lifts' Pp Pq
      (fun a b => ValRel H Nq Np leafQ leafP Pq Pp varOf a b ∧ LabRel a b) 0 0 0 0)
    (hfL : ∀ e ∈ wordNodesFrom K.fillL 0 0, (nodeData T lo tl hreaders turns lifts Pp e).length =
      nTurns X ws letterCup e.2.2)
    (hfR : ∀ e ∈ wordNodesFrom K.fillR 0 0, (nodeData T lo' tl' hreaders turns' lifts' Pq e).length =
      nTurns X' ws' letterCup' e.2.2)
    (hTp : TurnsIn X ws letterCup tabTurns (fun _ => True) K.fillL 0 0)
    (hpub : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      ∃ (a'' : ℕ) (tP : DecoLetter) (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ),
        (turnDataL T lo tl hreaders turns lifts Pp K.fillL 0)[m₀]? = some (.inl (a'', tP)) ∧
        (x₀, tP.2.1.1) ∈ varLetters K.fillL 0 0 ∧ tP.2.1.2 = 0 ∧
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a ∧
        Follows φ (turnValue H τ (leafBase Np) Pp (turnDataL T lo tl hreaders turns lifts Pp K.fillL 0) leafP m₀)
          a a' ∧
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x a')
    (hstart : ∀ (x₀ : ℕ × ℕ) (v : ℕ) (a : Fin RT.letters), (x₀, v) ∈ varLetters K.fillL 0 0 →
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
      ∃ (x₁ : ℕ × ℕ) (a₁ : Fin RT.letters), (x₁, varOf v) ∈ varLetters K.fillR 0 0 ∧
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 x₁ a₁ ∧
        RT.letterSort a₁ = RT.letterSort a)
    (hσ' : ∀ x, T.σ (X'.letterOf (dualLetter x)) * T.σ (X'.letterOf x) = 1)
    (hdualL' : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X'.letterOf x) * l) (X'.letterOf (dualLetter x)) = RT.dual (T.lo l (X'.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hfitR : ∀ e ∈ leafInfo (outP := outPC T X' ws') 1 K.fillR 0,
      (nodeReadLetters T X' ws' e.2.2 e.2.1).length = nTurns X' ws' letterCup' e.2.1)
    (U' : ℕ × ℕ → Prop) (hTq : TurnsIn X' ws' letterCup' tabTurns' U' K.fillR 0 0) (loT : Letter → Fin RT.letters)
    {m : ℕ} {dl : ℕ × DecoLetter}
    (hdm : (turnDataL T lo' tl' hreaders turns' lifts' Pq c' 0)[m]? = some (.inl dl))
    {x' : ℕ × ℕ} (hx' : K.OffAtR 0 x'.1) (hxm : (x', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hU : U' x')
    (hleaf : ∀ e ∈ leafInfo (outP := outPC T X' ws') 1 K.fillR 0, ∀ (i : ℕ) (b : Fin RT.letters),
      LeafTurn (R₀ := R₀) ws' tabTurns' e.1 e.2.1 x' i → (nodeReadLetters T X' ws' e.2.2 e.2.1)[i]? = some b →
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 x' b)
    (hZ : (nodeReadLetters T X' ws' 1 c')[m]? = some (loT dl.2.1)) :
    dl.2.2.1.2 = 0 ∧
      (∃ (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ), (x₀, dl.2.2.1.1) ∈ varLetters c' 0 0 ∧
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 c' 0 x₀ a ∧
        Follows φ (turnValue H τ (leafBase Nq) Pq (turnDataL T lo' tl' hreaders turns' lifts' Pq c' 0) leafQ m)
          a a' ∧ RT.letterSort a' = RT.letterSort (loT dl.2.1)) ∧
      ∃ (u : ℕ) (x : ℕ × ℕ), (x, u) ∈ varLetters c 0 0 ∧ dl.2.2.1.1 = varOf u := by
  subst hKL
  subst hKR
  exact slotFollows_ctx hact hmul hlo hM htab Nq Np leafQ leafP hq0 hp0 Pq Pp varOf hN hfL hfR hTp hpub hstart hσ'
    hdualL' hds hfitR U' hTq loT hdm hx' hxm hU hleaf hZ

end OffSite

end SymPlGH.Paper.Section14Record
