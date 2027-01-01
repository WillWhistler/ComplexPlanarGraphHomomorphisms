module

public import SymPlGH.Paper.Section14PlusC1BankKeyLamWin
public import SymPlGH.Paper.Section14PlusDiscC1DropFill

/-!
# The members printed for the local labels, with the names of the hidden readers read at the listed turns (proof of Lemma 14.36)

Only the coordinates of a local tensor affect the readers replaced and the labels read down
(`c1DropSig_eq_of_arity`). The explicit labels of a key of Rule 1 read the names of the hidden readers at the listed
turns (`c1NameOfTurns`); where the listed turns cover the readers that are kept, the prescription with these names
agrees with the prescription printed (`c1PresOf_turns`), so the member printed for every local label spans the local
matrix of the local tensor of the key at these labels with a nonzero scalar (`c1BankVecP_keyLam_turns`), the mask and
the prescription printed being read at the coordinates of the local tensor only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section DropSig

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Group G] {readers : Fin n → ℕ}

theorem c1DropSig_comp {u v w : List (Fin n)} {f₁ f₂ : Expr S u v} {g₁ g₂ : Expr S v w}
    {a₁ : Expr.Labels G readers f₁} {a₂ : Expr.Labels G readers f₂}
    {b₁ : Expr.Labels G readers g₁} {b₂ : Expr.Labels G readers g₂} (z : G)
    (h₁ : (⟨f₁, a₁⟩ : Σ e : Expr S u v, Expr.Labels G readers e) = ⟨f₂, a₂⟩)
    (h₂ : (⟨g₁, b₁⟩ : Σ e : Expr S v w, Expr.Labels G readers e) = ⟨g₂, b₂⟩) :
    (⟨Expr.comp f₁ g₁, (z, a₁, b₁)⟩ : Σ e : Expr S u w, Expr.Labels G readers e) = ⟨Expr.comp f₂ g₂, (z, a₂, b₂)⟩ := by
  cases h₁; cases h₂; rfl

theorem c1DropSig_tensor {u v u' v' : List (Fin n)} {f₁ f₂ : Expr S u v} {g₁ g₂ : Expr S u' v'}
    {a₁ : Expr.Labels G readers f₁} {a₂ : Expr.Labels G readers f₂}
    {b₁ : Expr.Labels G readers g₁} {b₂ : Expr.Labels G readers g₂} (z : G)
    (h₁ : (⟨f₁, a₁⟩ : Σ e : Expr S u v, Expr.Labels G readers e) = ⟨f₂, a₂⟩)
    (h₂ : (⟨g₁, b₁⟩ : Σ e : Expr S u' v', Expr.Labels G readers e) = ⟨g₂, b₂⟩) :
    (⟨Expr.tensor f₁ g₁, (z, a₁, b₁)⟩ : Σ e : Expr S (u ++ u') (v ++ v'), Expr.Labels G readers e) =
      ⟨Expr.tensor f₂ g₂, (z, a₂, b₂)⟩ := by
  cases h₁; cases h₂; rfl

/-- **Only the coordinates inside the expression affect the readers replaced and their labels read down**: two masks
that agree at the coordinates of `e` give the same expression with its labels. -/
theorem c1DropSig_eq_of_arity : ∀ (P P' : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e), (∀ j < Expr.arity e, P j = P' j) →
      (⟨dropReads P e, dropLab P e ℓ⟩ : Σ e' : Expr S u v, Expr.Labels G readers e') =
        ⟨dropReads P' e, dropLab P' e ℓ⟩
  | _, _, _, _, .coupon _, _, _ => rfl
  | _, _, _, _, .id _, _, _ => rfl
  | P, P', _, _, .read a, ℓ, h => by
      have h1 : P 1 = P' 1 := h 1 (by simp [Expr.arity])
      change (⟨readOrId (P 1) a, readOrIdLab (P 1) a ℓ⟩ : Σ e' : Expr S _ _, Expr.Labels G readers e') =
        ⟨readOrId (P' 1) a, readOrIdLab (P' 1) a ℓ⟩
      rw [h1]
  | P, P', _, _, .comp f g, ℓ, h => by
      rw [Expr.arity] at h
      exact c1DropSig_comp ℓ.1
        (c1DropSig_eq_of_arity (fun i => P (i + 1)) (fun i => P' (i + 1)) f ℓ.2.1
          (fun j hj => h (j + 1) (by omega)))
        (c1DropSig_eq_of_arity (fun i => P (i + (1 + Expr.arity f))) (fun i => P' (i + (1 + Expr.arity f))) g
          ℓ.2.2 (fun j hj => h (j + (1 + Expr.arity f)) (by omega)))
  | P, P', _, _, .tensor f g, ℓ, h => by
      rw [Expr.arity] at h
      exact c1DropSig_tensor ℓ.1
        (c1DropSig_eq_of_arity (fun i => P (i + 1)) (fun i => P' (i + 1)) f ℓ.2.1
          (fun j hj => h (j + 1) (by omega)))
        (c1DropSig_eq_of_arity (fun i => P (i + (1 + Expr.arity f))) (fun i => P' (i + (1 + Expr.arity f))) g
          ℓ.2.2 (fun j hj => h (j + (1 + Expr.arity f)) (by omega)))

end DropSig

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The untyped datum. -/
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
/-- The local matrix of an expression with mirrors at its labels. -/
local notation "𝐋𝐌" u:max ρ:max e:max μ:max => (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌)
  (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ e μ 1 1)

variable {ws : WordProgram} {c : CExpr (plusRD X 𝐑 𝐞𝐱).signature} {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []}
  {ps : List ℕ}


/-- **The prescription read off a local label with the names read at the listed turns**: at a coordinate of a reader
of the local tensor that is not replaced and not a variable of the text, covered by a listed turn (`hcov`), the names
read at the listed turns are the names `nameF` when `nmF l m` is the name of `nameF l` at the coordinate of the turn
`m` (`hnm`); so the two prescriptions agree there. -/
theorem c1PresOf_turns {r : ℕ} (codeF : Fin r → Fin ps.length → Fin 𝐝𝐋) (nameF : Fin r → ℕ → Fin 𝐝𝐋)
    (wc js : List ℕ) (nmF : Fin r → ℕ → Fin 𝐝𝐋) (hnm : ∀ (l : Fin r), ∀ m ∈ js, nmF l m = nameF l (wc.getD m 0))
    (l : Fin r) (i : ℕ)
    (hcov : (∀ j : Fin ps.length, ps.get j ≠ i) → (∃ z, (𝐓𝐋𝐔).kindAt 1 E i = .reader z) →
      ∃ m ∈ js, wc.getD m 0 = i) :
    c1PresOf E ps codeF (c1NameOfTurns wc js nmF) l i = c1PresOf E ps codeF nameF l i := by
  unfold c1PresOf
  by_cases hv : ∃ j : Fin ps.length, ps.get j = i
  · rw [dif_pos hv, dif_pos hv]
  · rw [dif_neg hv, dif_neg hv]
    by_cases hr : ∃ z, (𝐓𝐋𝐔).kindAt 1 E i = .reader z
    · rw [if_pos hr, if_pos hr]
      obtain ⟨m, hm, hmi⟩ := hcov (fun j hj => hv ⟨j, hj⟩) hr
      congr 1
      unfold c1NameOfTurns
      cases hf : js.find? (fun m => wc.getD m 0 == i) with
      | none =>
          have h0 := List.find?_eq_none.mp hf m hm
          rw [hmi] at h0
          simp at h0
      | some m' =>
          have h1 : (wc.getD m' 0 == i) = true := List.find?_some (p := fun m => wc.getD m 0 == i) hf
          have h2 : m' ∈ js := List.mem_of_find?_eq_some hf
          show nmF l m' = nameF l i
          rw [hnm l m' h2, beq_iff_eq.mp h1]
    · simp only [hr, ite_false]

set_option maxHeartbeats 4000000 in
/-- **The members printed for the local labels at the explicit labels of a key, with the names read at the listed
turns** (Lemma 14.36, with Lemma 14.37): as `c1BankVecP_keyLam_win`, where the mask printed and the prescription printed
at a local label agree with those of the key at the coordinates of the local tensor only, and the explicit labels read
the names of the hidden readers at the listed turns `js` covering the readers that are kept (`hcov`), their names
`nmF l m` those of the prescription printed at the coordinates `wc[m]` of the turns (`hnm`). -/
theorem c1BankVecP_keyLam_turns {N nb r : ℕ} [NeZero nb] (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (nodesP : Program (Input D × ℕ) (List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons
      (plusBndN X N))) (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X N) (S₀ := (plusRD X 𝐑 𝐞𝐱).signature))))
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    {I : Type} {eI : BitEncoding I} (addrP : Program I (Input D × ℕ) eI (prodBitEncoding (InputBits D) NB))
    (rhoIdxP : Program I ℕ eI NB) (qsP : Program I (List Bool) eI (listBitEncoding BB))
    (presP : Program (ℕ × (ℕ × I)) (Option (Fin 𝐝𝐋)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐝𝐋)))
    (liftP : Program I (Equiv.Perm (ClassVariant D DL DR C)) eI (stkBits (α := Equiv.Perm (ClassVariant D DL DR C))))
    (y : I) {x : Input D} {t : ℕ} (haddr : addrP.run y = (x, t))
    {u w v : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (eb : Expr (𝐔).signature w v)
    (hnodes : nodesP.run (x, t) = preN (plusBndN X N) eΛ) (hn : Narrow (plusBndN X N) eΛ)
    (hbankQ : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List Bool)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
      ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
          Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
            (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
            (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
        ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ (𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads (fun j => qs.getD j false) eΛ))
          ((𝐔).labelsToMirrors (dropReads (fun j => qs.getD j false) eΛ) μ)) = c • brep ⟨_, h⟩)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hρ : rhoIdxP.run y = (Fintype.equivFin _ ρ : ℕ))
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (c1PlusBody Q eΛ eb) = some a) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C))
    (codeF : Fin r → Fin ps.length → Fin 𝐝𝐋) (nameF : Fin r → ℕ → Fin 𝐝𝐋)
    (wc js : List ℕ) (nmF : Fin r → ℕ → Fin 𝐝𝐋)
    (hqs : ∀ j < Expr.arity eΛ, (qsP.run y).getD j false = Q (j + 1))
    (hpres : ∀ (l : Fin r) (k : ℕ), k < Expr.arity eΛ →
      presP.run (k, ((l : ℕ), y)) = c1PresOf E ps codeF nameF l (k + 1 + o))
    (hcov : ∀ i < Expr.arity eΛ, ¬ DropSlot (fun i => Q (i + 1)) eΛ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ z, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader z) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (hnm : ∀ (l : Fin r), ∀ m ∈ js, nmF l m = nameF l (wc.getD m 0))
    (hlift : liftP.run y = r') :
    ∀ l : Fin r, ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      𝐋𝐌 u ρ (c1KeyLam hw lw b (c1PlusLam Q eΛ) (c1PlusBody Q eΛ eb) harr)
          (c1MuLamOf E hw lw b Q harr o r' codeF (c1NameOfTurns wc js nmF) l) =
        c • brep ((c1BankVecP bankQ addrP rhoIdxP qsP
          (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
            (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
            (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP liftP)
          r nb).run y l) := by
  intro l
  obtain ⟨c, hc, he⟩ := c1BankVecP_spec X brep nodesP bankQ addrP rhoIdxP qsP presP liftP y haddr eΛ hnodes hn hbankQ
    ρ hρ (fun l k => presP.run (k, (l, y))) (fun _ _ => rfl) l
  refine ⟨c, hc, ?_⟩
  rw [← he, c1LM_keyLam X hw lw b Q harr o r' ρ codeF (c1NameOfTurns wc js nmF) l, hlift]
  let F : (Σ e' : Expr (𝐔).signature u w, Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e') →
      (plusML X 𝐑 𝐞𝐱).LMat := fun s => 𝐋𝐌 u ρ ((𝐔).toMirrors s.1) ((𝐔).labelsToMirrors s.1 s.2)
  have hF : ∀ (P : ℕ → Bool) (pres : ℕ → Option (Fin 𝐝𝐋)),
      𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads P eΛ)) ((𝐔).labelsToMirrors (dropReads P eΛ) (dropLab P eΛ
        (fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
          pres r' eΛ))) =
      F ⟨dropReads P eΛ, dropLab P eΛ (fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
        (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱) pres r' eΛ)⟩ := fun _ _ => rfl
  rw [hF, hF]
  congr 1
  have h1 := dropLab_fillL_congr (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱)
    (plusAct X 𝐑 𝐞𝐱) (fun i => Q (i + 1)) (fun i => c1PresOf E ps codeF (c1NameOfTurns wc js nmF) l (i + 1 + o))
    (fun k => presP.run (k, ((l : ℕ), y))) r' eΛ (fun i hi hd => by
      rw [hpres l i hi]
      exact c1PresOf_turns X codeF nameF wc js nmF hnm l (i + 1 + o) (hcov i hi hd))
  rw [h1]
  exact c1DropSig_eq_of_arity _ _ eΛ _ (fun j hj => (hqs j hj).symm)

end SymPlGH.Paper.Section14Record
