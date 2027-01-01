module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubBranch
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts

/-!
# The carriers of a public turn coordinate from the numbering of the turn slots (Section 14.10, Lemma 14.47;
Lemma 14.37)

When the turn coordinates of an expression are numbered leaf by leaf at its carriers (`TurnsIn`), two carriers of one
coordinate stand at one leaf with that coordinate (`turnsIn_carrier_leaf`), so at a leaf carrying each coordinate by
one letter the carrier is unique (`carrier_unique_turnsIn`). The public branch of the coordinate data follows in that
form (`pubBranch_ctx_turnsIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Carriers

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **Two letters of `U` carrying one turn coordinate stand at one leaf** with that coordinate, the coordinates being
numbered leaf by leaf at the letters of `U`. -/
theorem turnsIn_carrier_leaf {U : ℕ × ℕ → Prop} : ∀ (c : CExpr R₀.signature) (tb o : ℕ),
    TurnsIn X ws letterCup tabTurns U c tb o →
    ∀ (x x' : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      (x', k) ∈ turnLetters X ws letterCup tabTurns c tb o → U x → U x' →
      ∃ p e tbE, (p, e) ∈ leavesFrom c o ∧ (x, k) ∈ turnLetters X ws letterCup tabTurns e tbE p ∧
        (x', k) ∈ turnLetters X ws letterCup tabTurns e tbE p
  | .comp f g, tb, o, hT, x, x', k, h, h', hu, hu' => by
      rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h' with h' | h'
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnsIn_carrier_leaf f tb o hT.1 x x' k h h' hu hu'
        exact ⟨p, e, tbE, List.mem_append_left _ h1, h2, h3⟩
      · have := lt_of_turnsIn f tb o hT.1 x k h hu
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x' k h'
        omega
      · have := lt_of_turnsIn f tb o hT.1 x' k h' hu'
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k h
        omega
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnsIn_carrier_leaf g _ _ hT.2 x x' k h h' hu hu'
        exact ⟨p, e, tbE, List.mem_append_right _ h1, h2, h3⟩
  | .tensor f g, tb, o, hT, x, x', k, h, h', hu, hu' => by
      rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h' with h' | h'
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnsIn_carrier_leaf f tb o hT.1 x x' k h h' hu hu'
        exact ⟨p, e, tbE, List.mem_append_left _ h1, h2, h3⟩
      · have := lt_of_turnsIn f tb o hT.1 x k h hu
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x' k h'
        omega
      · have := lt_of_turnsIn f tb o hT.1 x' k h' hu'
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k h
        omega
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnsIn_carrier_leaf g _ _ hT.2 x x' k h h' hu hu'
        exact ⟨p, e, tbE, List.mem_append_right _ h1, h2, h3⟩
  | .cup q, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .cup q, tb, by simp [leavesFrom], h, h'⟩
  | .cap q, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .cap q, tb, by simp [leavesFrom], h, h'⟩
  | .table l s t, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .table l s t, tb, by simp [leavesFrom], h, h'⟩
  | .occ _, _, _, _, _, _, _, h, _, _, _ | .read _, _, _, _, _, _, _, h, _, _, _
  | .select _, _, _, _, _, _, _, h, _, _, _ | .identity _, _, _, _, _, _, _, h, _, _, _ => by
      simp [turnLetters] at h

/-- **The carrier of a turn coordinate at a leaf carrying each coordinate by one letter is unique**, the coordinates
being numbered leaf by leaf at the carriers. -/
theorem carrier_unique_turnsIn {c : CExpr R₀.signature}
    (hT : TurnsIn X ws letterCup tabTurns (CarrierAt X ws letterCup c) c 0 0)
    {x x' : ℕ × ℕ} {k : ℕ} (h : (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0)
    (h' : (x', k) ∈ turnLetters X ws letterCup tabTurns c 0 0) (hc : CarrierAt X ws letterCup c x)
    (hc' : CarrierAt X ws letterCup c x')
    (hinj : ∀ e, (x.1, e) ∈ leavesFrom c 0 → LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup)
      (tabTurns := tabTurns) e) : x' = x := by
  obtain ⟨p, e, tbE, he, h1, h2⟩ := turnsIn_carrier_leaf c 0 0 hT x x' k h h' hc hc'
  have hb := turnLetters_bounds_gen X ws letterCup tabTurns e tbE p x k h1
  have hx : x.1 = p := by
    have := leafCount_of_mem_leavesFrom c 0 he
    simp only at this
    omega
  exact (hinj e (hx ▸ he) tbE p x x' k h1 h2).symm

end Carriers

section Branch

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin R₀.letters → Bool} {tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx R₀.signature} {ρ : H} {σ : TSel R₀.readerCount}

/-- **The public branch of the coordinate data at a carrier of a common subterm** (Lemma 14.47): as
`pubBranch_ctx`, the turn coordinates of the second filling being numbered leaf by leaf at its carriers. -/
theorem pubBranch_ctx_turnsIn [RT.PrincipalReaders] (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 ρ σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
              chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s' *
              holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
              chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s *
              holeCorr T code act X ws ρE e vbE y bu ju)
    (htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 → tabTurns' l s t = tabTurns l s t)
    (hinjL : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      ∀ q q', q ∈ tabTurns l s t → q' ∈ tabTurns l s t → q.2 = q'.2 → q.1 = q'.1)
    (hT : TurnsIn X' ws' letterCup' tabTurns' (CarrierAt X' ws' letterCup' K.fillR) K.fillR 0 0)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {m : ℕ} {x' : ℕ × ℕ} (hx' : K.OffAtR 0 x'.1)
    (hturn' : (x', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hcar : CarrierAt X' ws' letterCup' K.fillR x')
    (hpub : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), LetterChainOK ws passes K.fillL x₀ s x ∧ K.OffAt 0 x₀.1 ∧
        (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y'[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) (V m) a a') :
    ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters K.fillR 0 0 ∧
        LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x₀ s x ∧
        (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y'[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s) (V m) a a' ∧
        ∀ x'', (x'', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0 → CarrierAt X' ws' letterCup' K.fillR x'' →
          ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x s' x'' ∧
            chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s' = 1 := by
  obtain ⟨x, m₀, hx, hm₀, rfl, hmm⟩ := turnLetters_ctx_rev K 0 0 0 0 (leavesOK_of_ctxMatch hM) htab x' m hx'
    hturn'
  obtain ⟨x₀, s, v, xs, a, a', is, hs, hx₀, hv, hsv, hk, hy, hsa, hf⟩ := hpub x m₀ hx hm₀ hmm.symm
  obtain ⟨s', h1, h2, -, h4⟩ := pubCoord_ctx hlo hM hcross hfree hseg htab hs hx₀ hx hv hm₀ hf
  refine ⟨_, _, s', xs, a, a', is, hsv ▸ h1, h2, hturn', hk, hy, hsa, h4, fun x'' h'' hc'' => ⟨[], ?_, rfl⟩⟩
  have hinj : ∀ e, ((K.offMap 0 0 x.1, x.2).1, e) ∈ leavesFrom K.fillR 0 →
      LeafTurnsInj (X := X') (ws := ws') (letterCup := letterCup') (tabTurns := tabTurns') e := by
    intro e he
    obtain ⟨hc1, hc2⟩ := leaf_not_comp K.fillR 0 _ he
    refine leafTurnsInj_of e hc1 hc2 fun l s t hel q q' hq hq' hqq => ?_
    subst hel
    have hL := leavesFrom_ctxR K 0 0 _ _ hx' he
    rw [htab _ l s t hL] at hq hq'
    exact hinjL _ l s t hL q q' hq hq' hqq
  exact (carrier_unique_turnsIn hT hturn' h'' hcar hc'' hinj).symm

end Branch

end SymPlGH.Paper.Section14Record
