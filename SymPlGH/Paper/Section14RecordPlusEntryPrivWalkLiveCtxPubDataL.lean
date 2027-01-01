module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCorr
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubData

/-!
# The premise `hpub` from the data of the turn slots (Section 14.10, Lemma 14.47; Lemma 14.37)

When the start variables and the values of the two oracles are those of their data of turn slots (`svOf`,
`turnValue`), the data are related at their values word node by word node on the common subterms (`ValRel`), the
public data at the public coordinates of common subterms are reference data, and the private variable of a public one
is its private copy, the public chains give the premise `hpub` (`hpub_of_data`, from `corr_of_nodesRel` and
`hpub_of_public`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section PubDataL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {lo lo' : Letter → Fin R₀.letters} {tl tl' : Letter → H → Letter}
  {hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {turns turns' : List (ℕ × DecoSel R₀ ℕ)} {lifts lifts' : List (List H)}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {y y' : List (Fin d)} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {K : SiteCtx R₀.signature}
include hact hmul

/-- **The premise `hpub` from the data of the turn slots** (Lemma 14.47): the public chains of the public
coordinates (`hch`, at the start variables `svOf` and the values `turnValue` of the public data), the data related at
their values on the common subterms with one datum per turn slot, reference data at the public coordinates of common
subterms, the private start variables and values those of the private data, the private variable of a public one its
private copy under the sources, the kinds of corresponding start variables equal, the private text tuple the public one
at the private copies, the sources naming the variables of readers of common subterms once, and every corresponding
start of a reader inside a hole a reader of the private copy, give `hpub` at every coordinate `m`. -/
theorem hpub_of_data (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (hq0 : leafQ 0 = (1, 1))
    (hp0 : leafP 0 = (1, 1)) (Pq Pp : DecoProgram) {srcs : List (Option ℕ)}
    {kind kindP : ℕ → LabShape RT.letters} {ps psP : List ℕ} {sv : ℕ → ℕ}
    {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hN : K.NodesRel T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' Pp Pq
      (ValRel H Nq Np leafQ leafP Pq Pp (Record.privVarOf srcs)) 0 0 0 0)
    (hfL : ∀ e ∈ wordNodesFrom K.fillL 0 0, (nodeData T lo tl hreaders₀ turns lifts Pp e).length =
      nTurns X ws letterCup e.2.2)
    (hfR : ∀ e ∈ wordNodesFrom K.fillR 0 0, (nodeData T lo' tl' hreaders₀ turns' lifts' Pq e).length =
      nTurns X' ws' letterCup' e.2.2)
    (hT : TurnsIn X ws letterCup tabTurns (fun _ => True) K.fillL 0 0)
    (hinl : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      ∃ dl, (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0)[m₀]? = some (.inl dl))
    (hsv : ∀ m, sv m = svOf (turnDataL T lo' tl' hreaders₀ turns' lifts' Pq K.fillR 0) m)
    (hV : ∀ m, V m = turnValue H τ (leafBase Nq) Pq (turnDataL T lo' tl' hreaders₀ turns' lifts' Pq K.fillR 0) leafQ m)
    (m : ℕ)
    (hch : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        (x₀, svOf (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) m₀) ∈ varLetters K.fillL 0 0 ∧
        LetterChainOK ws passes K.fillL x₀ s x ∧
        kindP (psP.getD (svOf (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) m₀) 0) = .reader xs ∧
        (y[svOf (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) m₀]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s)
          (turnValue H τ (leafBase Np) Pp (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) leafP m₀) a a')
    (hkind : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      kind (ps.getD (sv m) 0) = kindP (psP.getD (svOf (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) m₀) 0))
    (hy : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → y'[Record.privVarOf srcs v]? = y[v]?)
    (hsrc : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → K.OffAt 0 x₀.1 →
      srcs[K.varMap 0 0 0 x₀.1 v]? = some (some v) ∧ ∀ i, srcs[i]? = some (some v) → i = K.varMap 0 0 0 x₀.1 v)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0) :
    ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), LetterChainOK ws passes K.fillL x₀ s x ∧
        ((K.OffAt 0 x₀.1 ∧ (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v) ∨
          (∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
            CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧ oE ≤ x₀.1 ∧ x₀.1 < oE + leafCount e ∧
            ∀ u', StartCorr x₀ u' → (u', sv m) ∈ varLetters K.fillR 0 0)) ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y'[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s) (V m) a a' :=
  hpub_of_public StartCorr m hch
    (fun x m₀ hx hm hmm => by
      obtain ⟨dl, hdl⟩ := hinl x m₀ hx hm
      obtain ⟨h1, h2⟩ := corr_of_nodesRel hact hmul T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' X X' ws ws'
        letterCup letterCup' tabTurns Nq Np leafQ leafP hq0 hp0 Pq Pp (Record.privVarOf srcs) K hN hfL hfR hT hx hm hdl
      rw [hmm] at h1 h2
      exact ⟨by rw [hsv, h2], by rw [hV, h1], hkind x m₀ hx hm hmm⟩)
    hy hsrc hhole

end PubDataL

end SymPlGH.Paper.Section14Record
