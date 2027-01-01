module

public import SymPlGH.Paper.Section14PlusDiscCOffRoot
public import SymPlGH.Paper.Section14PlusDiscCOffFamP
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnOn
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnWindow
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosCap

/-!
# The entry of Rule 1 whose local window holds a coordinate (proof of Lemma 14.36)

The windows of the labels of the subexpressions of an expression at two positions meet only where one position
extends the other (`window_prefix`). At the closed disc with seams of the root, the local tensor of an entry
`(local u (some l) b, p)` of Rule 1 sits at `p ++ [compL]`, with the window `offAt E p + 1, …` of `arity` labels of
its expansion; a local tensor in its port has no composite inside, so no other entry of Rule 1 has its local tensor
inside it, and the entries of Rule 1 whose windows hold a coordinate are one (`c1Pos_unique`). So the entry, by its
index in the family, and the place of the coordinate in its window are found by a program on the input and the
coordinate, from the tokens of the symbolic disc and the position tables (`c1EntP_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram
  inProgram_run entProgram entProgram_run enumProgram enumProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  optCaseE optCaseE_run leP leP_run ltP ltP_run subP subP_run addP addP_run)

/-! ## Windows of positions -/

section Windows

variable {n : ℕ} {S : CouponSignature n}

/-- **The window of the subexpression at a position lies in the labels**: its coordinate and its number of labels
add to at most the number of labels. -/
theorem offAt_add_subArity_le : ∀ {u v : List (Fin n)} (e : Expr S u v) (q : List Step),
    offAt e q + subArity e q ≤ Expr.arity e
  | _, _, e, [] => by rw [offAt_nil, subArity_nil]; omega
  | _, _, .coupon _, s :: _ => by cases s <;> simp only [offAt, subArity] <;> omega
  | _, _, .id _, s :: _ => by cases s <;> simp only [offAt, subArity] <;> omega
  | _, _, .read _, s :: _ => by cases s <;> simp only [offAt, subArity] <;> omega
  | _, _, .comp f g, s :: q => by
      have hf := offAt_add_subArity_le f q
      have hg := offAt_add_subArity_le g q
      cases s <;> simp only [offAt, subArity, Expr.arity] <;> omega
  | _, _, .tensor f g, s :: q => by
      have hf := offAt_add_subArity_le f q
      have hg := offAt_add_subArity_le g q
      cases s <;> simp only [offAt, subArity, Expr.arity] <;> omega

/-- **Two windows that meet belong to positions of which one extends the other.** -/
theorem window_prefix : ∀ {u v : List (Fin n)} (e : Expr S u v) (q₁ q₂ : List Step) (j : ℕ),
    offAt e q₁ ≤ j → j < offAt e q₁ + subArity e q₁ → offAt e q₂ ≤ j → j < offAt e q₂ + subArity e q₂ →
    q₁ <+: q₂ ∨ q₂ <+: q₁
  | _, _, _, [], _, _, _, _, _, _ => .inl (List.nil_prefix)
  | _, _, _, _ :: _, [], _, _, _, _, _ => .inr (List.nil_prefix)
  | _, _, .coupon _, s :: _, _ :: _, _, h1, h2, _, _ => by
      cases s <;> simp only [offAt, subArity] at h1 h2 <;> omega
  | _, _, .id _, s :: _, _ :: _, _, h1, h2, _, _ => by
      cases s <;> simp only [offAt, subArity] at h1 h2 <;> omega
  | _, _, .read _, s :: _, _ :: _, _, h1, h2, _, _ => by
      cases s <;> simp only [offAt, subArity] at h1 h2 <;> omega
  | _, _, .comp f g, s₁ :: r₁, s₂ :: r₂, j, h1, h2, h3, h4 => by
      have a1 := offAt_add_subArity_le f r₁
      have a2 := offAt_add_subArity_le f r₂
      cases s₁ <;> cases s₂ <;> simp only [offAt, subArity] at h1 h2 h3 h4 <;> try omega
      · rcases window_prefix f r₁ r₂ (j - 1) (by omega) (by omega) (by omega) (by omega) with h | h
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · rcases window_prefix g r₁ r₂ (j - 1 - Expr.arity f) (by omega) (by omega) (by omega) (by omega) with h | h
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
  | _, _, .tensor f g, s₁ :: r₁, s₂ :: r₂, j, h1, h2, h3, h4 => by
      have a1 := offAt_add_subArity_le f r₁
      have a2 := offAt_add_subArity_le f r₂
      cases s₁ <;> cases s₂ <;> simp only [offAt, subArity] at h1 h2 h3 h4 <;> try omega
      · rcases window_prefix f r₁ r₂ (j - 1) (by omega) (by omega) (by omega) (by omega) with h | h
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · rcases window_prefix g r₁ r₂ (j - 1 - Expr.arity f) (by omega) (by omega) (by omega) (by omega) with h | h
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

end Windows

/-! ## Entries of Rule 1 at their positions -/

section Entries

variable {W A : Type} (K : Kinds W A)

/-- The parts of a local tensor in its port are local tensors in their ports. -/
theorem InPort.sub : ∀ {t : Term W A} (q : List Step) {v : Term W A}, InPort K t → t.sub q = some v → InPort K v
  | _, [], _, h, hs => by simp only [Term.sub, Option.some.injEq] at hs; exact hs ▸ h
  | _, _ :: _, _, .ident _, hs => by simp [Term.sub] at hs
  | _, _ :: _, _, .cup _, hs => by simp [Term.sub] at hs
  | _, _ :: _, _, .atom _ _, hs => by simp [Term.sub] at hs
  | _, s :: q, _, .tensor hf hg, hs => by
      cases s <;> simp only [Term.sub, reduceCtorEq] at hs
      · exact InPort.sub q hf hs
      · exact InPort.sub q hg hs

theorem InPort.not_comp {f g : Term W A} (h : InPort K (.comp f g)) : False := by cases h

/-- **The local tensors of two entries of Rule 1 of a valid disc**: where the position of one extends that of the
other, they are one position. -/
theorem c1Pos_unique {Δ : Disc W A} (hv : Δ.Valid K) {u₁ u₂ : List W} {l₁ l₂ : Term W A} {b₁ b₂ : Body W A}
    {p₁ p₂ : List Step} (h₁ : (Disc.local u₁ (some l₁) b₁, p₁) ∈ Δ.family)
    (h₂ : (Disc.local u₂ (some l₂) b₂, p₂) ∈ Δ.family) (hp : p₁ ++ [Step.compL] <+: p₂ ++ [Step.compL]) :
    p₁ = p₂ := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨hsub₁, hv₁⟩ := Disc.family_sub K Δ hv _ h₁
  have hsub₂ := (Disc.family_sub K Δ hv _ h₂).1
  have hin : InPort K l₁ := hv₁.2.1
  rcases List.eq_nil_or_concat s with rfl | ⟨s₀, c, rfl⟩
  · simpa using hs
  · exfalso
    have he : p₂ = p₁ ++ Step.compL :: s₀ ∧ Step.compL = c := by
      have : p₂ ++ [Step.compL] = (p₁ ++ Step.compL :: s₀) ++ [c] := by rw [← hs]; simp
      exact List.append_inj' this rfl |>.imp id (fun h => by simpa using h)
    rw [he.1] at hsub₂
    have hc : (Δ.term K).sub (p₁ ++ Step.compL :: s₀) = l₁.sub s₀ := by
      rw [Term.sub_append _ p₁ _ _ hsub₁]; rfl
    rw [hc] at hsub₂
    exact InPort.not_comp K (InPort.sub K s₀ hin hsub₂)

end Entries

/-! ## The search as a program -/

section Prog

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (lensP : Program I (List ℕ) eI LNB) (toksP : Program I (List (DTok P)) eI (dtoksBits P))

/-- The encoding of an entry of the family with its index. -/
abbrev c1EntB (P : PlusData) : BitEncoding (ℕ × (List Step × DTok P)) := prodBitEncoding NB (famEntB P)

/-- The encoding of an entry with the input and the coordinate. -/
abbrev c1CtxB (P : PlusData) (eI : BitEncoding I) : BitEncoding ((ℕ × (List Step × DTok P)) × (I × ℕ)) :=
  prodBitEncoding (c1EntB P) (prodBitEncoding eI NB)

/-- **Does a window hold a coordinate**: the window of a part, where there is one. -/
def c1Win (pos : Option (ℕ × ℕ)) (j : ℕ) : Bool :=
  match pos with
  | some (o, s) => decide (o ≤ j) && decide (j < o + s)
  | none => false

/-- The input. -/
def c1XP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) I (c1CtxB P eI) eI :=
  (projectFirst eI NB).comp (projectSecond (c1EntB P) _)

/-- The coordinate. -/
def c1JP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) ℕ (c1CtxB P eI) NB :=
  (projectSecond eI NB).comp (projectSecond (c1EntB P) _)

/-- The position of the local tensor of the entry. -/
def c1QP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) (List Step) (c1CtxB P eI) stepsBits :=
  appP ((projectFirst stepsBits (dtokBits P)).comp ((projectSecond NB (famEntB P)).comp (entProgram (c1EntB P))))
    (singleProgram (constant _ stepBits Step.compL))

/-- The tag of the first token of the entry. -/
def c1TagP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) ℕ (c1CtxB P eI) NB :=
  (projectFirst NB _).comp ((projectSecond stepsBits (dtokBits P)).comp
    ((projectSecond NB (famEntB P)).comp (entProgram (c1EntB P))))

/-- The coordinate and the number of labels of the part at the position of the local tensor of the entry. -/
def c1PosP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) (Option (ℕ × ℕ)) (c1CtxB P eI)
    (optionBitEncoding (prodBitEncoding NB NB)) :=
  coSPosP (lensP.comp c1XP) (toksP.comp c1XP) c1QP

/-- **The test of an entry**: an entry of Rule 1 whose local window holds the coordinate. -/
def c1TestP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) Bool (c1CtxB P eI) BB :=
  let o : Program ((ℕ × ℕ) × ((ℕ × (List Step × DTok P)) × (I × ℕ))) ℕ _ NB :=
    (projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB))
  let s : Program ((ℕ × ℕ) × ((ℕ × (List Step × DTok P)) × (I × ℕ))) ℕ _ NB :=
    (projectSecond NB NB).comp (entProgram (prodBitEncoding NB NB))
  andP (andP (leP c1TagP (natProgram 1)) (leP (natProgram 1) c1TagP))
    (optCaseE (c1PosP lensP toksP) (andP (leP o (inProgram c1JP)) (ltP (inProgram c1JP) (addP o s)))
      (constant _ BB false))

/-- The index of the entry and the place of the coordinate in its window. -/
def c1OutP : Program ((ℕ × (List Step × DTok P)) × (I × ℕ)) (ℕ × ℕ) (c1CtxB P eI) (prodBitEncoding NB NB) :=
  ((projectFirst NB (famEntB P)).comp (entProgram (c1EntB P))).fanout
    (subP c1JP (optCaseE (c1PosP lensP toksP) ((projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB)))
      (natProgram 0)))

/-- **The entry of Rule 1 whose local window holds a coordinate**, by its index, with the place of the coordinate in
the window, as a program on the input and the coordinate. -/
def c1EntP : Program (I × ℕ) (ℕ × ℕ) (prodBitEncoding eI NB) (prodBitEncoding NB NB) :=
  getDP (natProgram 0) (mapWithProgram (filterWithProgram (enumProgram (coFamP (toksP.comp (projectFirst eI NB))))
    (c1TestP lensP toksP)) (c1OutP lensP toksP)) (0, 0)

theorem c1TestP_run (e : ℕ × (List Step × DTok P)) (z : I × ℕ) :
    (c1TestP lensP toksP).run (e, z) =
      (decide (e.2.2.1 = 1) && c1Win ((c1PosP lensP toksP).run (e, z)) z.2) := by
  simp only [c1TestP, andP_run, leP_run, optCaseE_run, c1TagP, c1JP, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, natProgram_run, inProgram_run, ltP_run, addP_run, constant_run]
  cases (c1PosP lensP toksP).run (e, z) with
  | none => simp [c1Win]
  | some a =>
    obtain ⟨o, s⟩ := a
    by_cases h : e.2.2.1 = 1
    · simp [c1Win, h]
    · simp only [c1Win, h, decide_false, Bool.false_and, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

theorem c1OutP_run (e : ℕ × (List Step × DTok P)) (z : I × ℕ) :
    (c1OutP lensP toksP).run (e, z) = (e.1, z.2 - (((c1PosP lensP toksP).run (e, z)).map Prod.fst).getD 0) := by
  simp only [c1OutP, Program.fanout_run, Program.comp_run, projectFirst_run, entProgram_run, subP_run, c1JP,
    projectSecond_run, optCaseE_run, natProgram_run]
  cases (c1PosP lensP toksP).run (e, z) <;> rfl

theorem c1QP_run (e : ℕ × (List Step × DTok P)) (z : I × ℕ) :
    (c1QP (eI := eI)).run (e, z) = e.2.1 ++ [Step.compL] := by
  simp [c1QP, appP_run, singleProgram_run, entProgram_run, constant_run]

theorem c1XP_run (e : ℕ × (List Step × DTok P)) (z : I × ℕ) : (c1XP (P := P) (eI := eI)).run (e, z) = z.1 := by
  simp [c1XP]

/-- The filtered list of an indexed list whose test holds at one index only. -/
theorem filter_mapIdx_single {α : Type} (f : ℕ × α → Bool) (t : ℕ) :
    ∀ (L : List α) (s : ℕ), (∀ k (hk : k < L.length), f (k + s, L[k]) = true ↔ k + s = t) → s ≤ t →
      t < L.length + s → (L.mapIdx fun k a => (k + s, a)).filter f = ((L[t - s]?).map fun a => (t, a)).toList
  | [], _, _, _, h => by simp at h; omega
  | a :: L, s, hf, hs, ht => by
      rw [List.mapIdx_cons]
      have htail : (L.mapIdx fun i a => (i + 1 + s, a)) = L.mapIdx fun k a => (k + (s + 1), a) := by
        congr 1; funext k a; congr 1; omega
      have h0 := hf 0 (by simp)
      simp only [Nat.zero_add, List.getElem_cons_zero] at h0
      by_cases hst : s = t
      · subst hst
        have hrest : (L.mapIdx fun k a => (k + (s + 1), a)).filter f = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          rw [List.mem_iff_getElem] at he
          obtain ⟨k, hk, rfl⟩ := he
          simp only [List.length_mapIdx] at hk
          have := hf (k + 1) (by simp; omega)
          simp only [List.getElem_mapIdx, List.getElem_cons_succ] at this ⊢
          rw [show k + (s + 1) = k + 1 + s by omega]
          intro h; have := this.mp h; omega
        simp [h0.mpr rfl, htail, hrest]
      · have hf0 : f (s, a) = false := by
          cases h : f (s, a)
          · rfl
          · exact absurd (h0.mp h) hst
        rw [List.filter_cons, Nat.zero_add, hf0, htail]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [filter_mapIdx_single f t L (s + 1) (fun k hk => by
            have := hf (k + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at this
            rw [show k + (s + 1) = k + 1 + s by omega]; exact this) (by omega) (by simp at ht; omega)]
        rw [show t - s = (t - (s + 1)) + 1 by omega, List.getElem?_cons_succ]

end Prog

/-! ## At the root -/

section Root

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4800000

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐖" => runWs X Cp r
local notation "𝐊" => plusKinds 𝐂 r.program
local notation "𝐟𝐥" => flatten 𝐂 r.program

/-- Related lists at an index. -/
theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {i : ℕ} {b : β}, l'[i]? = some b →
      ∃ a, l[i]? = some a ∧ R a b
  | _, _, List.Forall₂.nil, _, _, h => by simp at h
  | a :: _, _ :: _, List.Forall₂.cons hab t, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨a, rfl, hab⟩
  | _ :: _, _ :: _, List.Forall₂.cons _ t, i + 1, _, h => by
      simp only [List.getElem?_cons_succ] at h ⊢; exact forall₂_getElem?_right t h

/-- The tag of the first token of a symbolic disc is `1` exactly at a disc of Rule 1 with a local tensor. -/
theorem stoks_head_tag {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (d : SDisc P) :
    ((Disc.stoks Cat ws d).headD dtokNil).1 = 1 ↔ ∃ p l b, d = .local p (some l) b := by
  cases d with
  | «local» p lam b => cases lam <;> simp [Disc.stoks]
  | wrap => simp [Disc.stoks]
  | bend => simp [Disc.stoks]
  | pairing => simp [Disc.stoks]
  | bendFront => simp [Disc.stoks]

/-- **The entry of Rule 1 of the closed disc with seams of the root whose local window holds a coordinate**, by its
index in the family, with the place of the coordinate in the window, as a program on the input and the
coordinate (proof of Lemma 14.36). -/
theorem c1EntP_exists :
    ∃ entP : Program (Input D × ℕ) (ℕ × ℕ) (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB NB),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
          ∀ {t : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
            {b : Body Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {p : List Step}
            {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
            CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) →
            ∀ jD, offAt tD.E p + 1 ≤ jD → jD < offAt tD.E p + 1 + Expr.arity el →
              entP.run (x, jD) = (t, jD - 1 - offAt tD.E p) := by
  obtain ⟨toksP, lensP, hdata⟩ := coRootData_exists X H.concrete H.mapCosts
  refine ⟨c1EntP lensP toksP, ?_⟩
  intro x r root h tD hΔ t u l b p a b' el qs hft hl jD hlo hhi
  obtain ⟨Δs, hDR, ht, hlens⟩ := hdata x r root h tD hΔ
  have hdv : tD.Δ.Valid 𝐊 := (c1HidTurns_root_facts X H h tD hΔ).1
  -- the position program at an entry
  have hpos : ∀ (e : ℕ × (List Step × DTok (plusDataAt X 𝐑 𝐞𝐱))),
      (c1PosP lensP toksP).run (e, (x, jD)) =
        ((tD.Δ.term 𝐊).sub (e.2.1 ++ [Step.compL])).map fun _ =>
          (offAt tD.E (e.2.1 ++ [Step.compL]), subArity tD.E (e.2.1 ++ [Step.compL])) := by
    intro e
    have := coRootPos_spec X toksP lensP c1XP c1QP (e, (x, jD)) tD hDR
      (by rw [c1XP_run]; exact ht) (by rw [c1XP_run]; exact hlens)
    rw [c1QP_run] at this
    exact this
  -- the window of the entry `t`
  have hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hft
  have hsub := Disc.family_sub_term 𝐊 tD.Δ _ hmem
  have hp : compressedSub (𝐟𝐥 (Disc.term 𝐊 tD.Δ)) p = some (.comp (𝐟𝐥 l) (𝐟𝐥 (Body.term 𝐊 b))) :=
    compressedSub_flatten hsub
  have ho : offAt tD.E (p ++ [Step.compL]) = offAt tD.E p + 1 := compressedSub_offAt_left hp tD.hE
  have hsa : subArity tD.E (p ++ [Step.compL]) = Expr.arity el := by
    rw [compressedSub_subArity hp tD.hE, arityC_eq 𝐖 hl]
  have hsl : (tD.Δ.term 𝐊).sub (p ++ [Step.compL]) = some l := by
    rw [Term.sub_append _ p _ _ hsub]; simp [Disc.term, Term.sub]
  -- the family of the symbolic disc
  have hrel := family_rel _ _ hDR
  have hlen := hrel.length_eq
  have hnd := nodup_family tD.Δ
  have hfam := coFamP_run (toksP.comp (projectFirst (InputBits D) NB)) 𝐂 r.program Δs (x, jD)
    (by rw [Program.comp_run, projectFirst_run]; exact ht)
  have htl : t < tD.Δ.family.length := (List.getElem?_eq_some_iff.mp hft).1
  -- the test holds at `t` only
  have htest : ∀ k (hk : k < (famToks 𝐂 r.program Δs.family).length),
      (c1TestP lensP toksP).run ((k + 0, (famToks 𝐂 r.program Δs.family)[k]), (x, jD)) = true ↔ k + 0 = t := by
    intro k hk
    have hk' : k < tD.Δ.family.length := by simp [famToks] at hk; omega
    obtain ⟨⟨dk, qk⟩, hdk⟩ : ∃ e, tD.Δ.family[k]? = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨⟨dsk, qsk⟩, hdsk, hqk, hRk⟩ := forall₂_getElem?_right hrel hdk
    simp only at hqk hRk
    subst hqk
    have hfk : (famToks 𝐂 r.program Δs.family)[k] = (qsk, (Disc.stoks 𝐂 r.program dsk).headD dtokNil) := by
      simp [famToks, List.getElem?_eq_some_iff.mp hdsk |>.2]
    rw [c1TestP_run, hfk, hpos]
    simp only [Nat.add_zero]
    constructor
    · intro hT
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
      obtain ⟨hT1, hT2⟩ := hT
      obtain ⟨p₁, l₁, b₁, rfl⟩ := (stoks_head_tag 𝐂 r.program dsk).mp hT1
      obtain ⟨u₂, l₂, b₂, rfl⟩ : ∃ u₂ l₂ b₂, dk = .local u₂ (some l₂) b₂ := by
        cases dk with
        | «local» p' lam b'' => cases lam with
          | none => exact absurd hRk (by simp [DiscRel])
          | some l' => exact ⟨_, _, _, rfl⟩
        | wrap => exact absurd hRk (by simp [DiscRel])
        | bend => exact absurd hRk (by simp [DiscRel])
        | pairing => exact absurd hRk (by simp [DiscRel])
        | bendFront => exact absurd hRk (by simp [DiscRel])
      have hmk : (Disc.local u₂ (some l₂) b₂, qsk) ∈ tD.Δ.family := List.mem_of_getElem? hdk
      cases hs : (tD.Δ.term 𝐊).sub (qsk ++ [Step.compL]) with
      | none => rw [hs] at hT2; simp [c1Win] at hT2
      | some _ =>
        rw [hs] at hT2
        simp only [Option.map_some, c1Win, Bool.and_eq_true, decide_eq_true_eq] at hT2
        have hq : qsk = p := by
          rcases window_prefix tD.E (qsk ++ [Step.compL]) (p ++ [Step.compL]) jD hT2.1 hT2.2
              (by rw [ho]; omega) (by rw [ho, hsa]; omega) with hpre | hpre
          · exact c1Pos_unique 𝐊 hdv hmk hmem hpre
          · exact (c1Pos_unique 𝐊 hdv hmem hmk hpre).symm
        subst hq
        have h1 : (tD.Δ.family.map Prod.snd)[k]? = some qsk := by simp [hdk]
        have h2 : (tD.Δ.family.map Prod.snd)[t]? = some qsk := by simp [hft]
        rw [List.getElem?_eq_getElem (by simpa using hk')] at h1
        rw [List.getElem?_eq_getElem (by simpa using htl)] at h2
        exact (hnd.getElem_inj_iff).mp ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    · rintro rfl
      rw [hft] at hdk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdk)
      have hT1 : ((Disc.stoks 𝐂 r.program dsk).headD dtokNil).1 = 1 := by
        rw [stoks_head_tag]
        cases dsk with
        | «local» p' lam b'' => cases lam with
          | none => exact absurd hRk (by simp [DiscRel])
          | some l' => exact ⟨_, _, _, rfl⟩
        | wrap => exact absurd hRk (by simp [DiscRel])
        | bend => exact absurd hRk (by simp [DiscRel])
        | pairing => exact absurd hRk (by simp [DiscRel])
        | bendFront => exact absurd hRk (by simp [DiscRel])
      rw [hsl]
      simp only [hT1, decide_true, Option.map_some, c1Win, ho, hsa, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      omega
  -- the run
  have hlenF : (famToks 𝐂 r.program Δs.family).length = tD.Δ.family.length := by simp [famToks, hlen]
  have hflt := filter_mapIdx_single (fun e => (c1TestP lensP toksP).run (e, (x, jD))) t
    (famToks 𝐂 r.program Δs.family) 0 htest (Nat.zero_le _) (by rw [hlenF]; omega)
  have hmi : ((famToks 𝐂 r.program Δs.family).mapIdx fun k a => (k + 0, a)) =
      (famToks 𝐂 r.program Δs.family).mapIdx fun k a => (k, a) := rfl
  simp only [c1EntP, getDP_run, natProgram_run, mapWithProgram_run, filterWithProgram_run, enumProgram_run]
  rw [hfam, ← hmi, hflt]
  obtain ⟨⟨dt, qt⟩, hdt⟩ : ∃ e, (famToks 𝐂 r.program Δs.family)[t]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlenF]; exact htl)⟩
  obtain ⟨⟨dst, qst⟩, hdst, hqt, -⟩ := forall₂_getElem?_right hrel hft
  have hqt' : dt = p := by
    simp only [famToks, List.getElem?_map, hdst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdt
    simp only at hqt
    rw [← hdt.1, hqt]
  simp only [Nat.sub_zero, hdt, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
    List.getD_cons_zero, c1OutP_run, hpos, hqt', hsl, Option.map_some, Option.getD_some, ho]
  congr 1
  omega

end Root

end SymPlGH.Paper.Section14Record
