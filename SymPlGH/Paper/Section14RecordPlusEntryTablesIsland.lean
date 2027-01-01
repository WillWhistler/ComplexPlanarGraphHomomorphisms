module

public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusEntryProbeCoupons
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteIslandLabels
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankL

/-!
# The island input of the tables of the entries of the expansion

The tables of the entries of `D⁺` (Lemma 14.37; Section 14.10, 'The table') hold the local matrices, gates, identities
and leaf rows of the island evaluation of `D⁺`. Their input is read off the route `R` and the further keys `ex` alone:

* the local expressions (`plusIslandEx`): the coupon of every closure key `.tab l u v false` of `ex` between its words
  (`plusCloseExL`), and at the typing of the route the closure, unit and split entries of the island cores of the route
  read in `D⁺` (`plusRouteLocalsL`);
* the words of the leaves (`plusIslandZs`): the word `W.take n` of every readout key `.flip l W n` of `ex`, and the leaf
  entries of the island cores of the route on them (`plusRouteLeavesL`);
* the leaf expressions (`plusIslandFx`): every expression of size at most `plusIslandFxN`; they contain every expansion
  of a leaf node with tied leg words over every expansion of `D⁺` whose leaf entries are those leaf entries, at every
  rail (`plusIslandFx_mem`);
* the bound of the ports (`plusIslandK`): the bound of the island cores on the words of the leaves and the lengths of
  the words of the local expressions, the leaf entries and the coupons;
* the gate family of the strips of the route over `D⁺` (`plusStripGate`) with its labels (`plusGateLabelsAt`): the
  labelling of top label `1` consistent at every lift, and the only one, when there is one;
* a bank of the probe rows at the lifts at the input words of at most `plusIslandK + 2` letters, at a coupon matrix
  `m` (`plusIslandBankAt`), when there is one (`plusIslandBankAt_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## Labels of forced expressions -/

section Forced

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] (readers : Fin n → ℕ)

/-- **The labels `1` of an expression with no reader.** -/
def forcedOnes : ∀ {u v : List (Fin n)} (e : OExpr S u v), SymPlGH.Record.Direct.ForcedBy (fun _ => True) e →
    Expr.Labels G readers e
  | _, _, .coupon _, _ => (1 : G)
  | _, _, .id _, _ => (1 : G)
  | _, _, .read _, h => absurd h id
  | _, _, .comp f g, h => ((1 : G), forcedOnes f h.1, forcedOnes g h.2)
  | _, _, .tensor f g, h => ((1 : G), forcedOnes f h.1, forcedOnes g h.2)

end Forced

section Route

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-! ## The local expressions -/

/-- An expression of `D⁺` with its words. -/
abbrev PlusExprS : Type := Σ u v, OExpr (plusRD X R ex).signature u v

/-- **The coupons of the closure keys of `ex`**: the coupon of every key `.tab l u v false` of `ex` between its words. -/
def plusCloseExL : List (PlusExprS X R ex) :=
  ex.filterMap fun k => match k with
    | .tab l u v false => (plusCouponAt X R ex (keyAt X R ex (.tab l u v false) u v) u v).map fun e => ⟨_, _, e⟩
    | _ => none

/-- **The coupon of a closure key of `ex` between its words is listed.** -/
theorem mem_plusCloseExL {l : ℕ} {u v : Word} (hk : PlusKey.tab l u v false ∈ ex)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusCouponAt X R ex (keyAt X R ex (.tab l u v false) u v) u v = some e) :
    (⟨_, _, e⟩ : PlusExprS X R ex) ∈ plusCloseExL X R ex :=
  List.mem_filterMap.mpr ⟨_, hk, by simp only [he, Option.map_some]⟩

/-- The closure, unit and split entries of the island cores of the route, read in `D⁺`, at the typing of the route. -/
def plusRouteLocalsK : List (PlusExprS X (routeTyping X) ex) :=
  (coreLocals (𝕋) (routeKeyData X (routeTyping X)) (𝕋).islandLabel).filterMap fun p =>
    (plusIslandOf X (routeTyping X) ex (kitCoreTable X) p.1 p.2.1 p.2.2).map fun e => ⟨_, _, e⟩

open Classical in
/-- **The closure, unit and split entries of the island cores of the route, read in `D⁺`**, at the typing of the
route; none at any other typing. -/
def plusRouteLocalsL : List (PlusExprS X R ex) :=
  if h : R = routeTyping X then by subst h; exact plusRouteLocalsK X ex else []

open Classical in
theorem plusRouteLocalsL_route : plusRouteLocalsL X (routeTyping X) ex = plusRouteLocalsK X ex := by
  unfold plusRouteLocalsL
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

/-- **The local expressions of the island evaluation of `D⁺`.** -/
def plusIslandExL : List (PlusExprS X R ex) := plusCloseExL X R ex ++ plusRouteLocalsL X R ex

/-- The number of the local expressions. -/
abbrev plusIslandExN : ℕ := (plusIslandExL X R ex).length

/-- **The local expressions of the island evaluation of `D⁺`**, enumerated. -/
def plusIslandEx : Fin (plusIslandExN X R ex) → Σ u v, OExpr (plusRD X R ex).signature u v :=
  fun i => (plusIslandExL X R ex).get i

theorem plusIslandEx_of_mem {E : PlusExprS X R ex} (h : E ∈ plusIslandExL X R ex) : ∃ i, plusIslandEx X R ex i = E := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  exact ⟨i, hi⟩

/-- **The coupon of a closure key of `ex` between its words is a local expression.** -/
theorem plusIslandEx_close {l : ℕ} {u v : Word} (hk : PlusKey.tab l u v false ∈ ex)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusCouponAt X R ex (keyAt X R ex (.tab l u v false) u v) u v = some e) :
    ∃ i, plusIslandEx X R ex i = ⟨_, _, e⟩ :=
  plusIslandEx_of_mem X R ex (List.mem_append_left _ (mem_plusCloseExL X R ex hk he))

/-- **An entry of the island cores of the route read in `D⁺` at a listed closure, unit or split is a local
expression**, at the typing of the route. -/
theorem plusIslandEx_route {l : ℕ} {u v : Word}
    (hl : (l, u, v) ∈ coreLocals (𝕋) (routeKeyData X (routeTyping X)) (𝕋).islandLabel)
    {e : OExpr (plusRD X (routeTyping X) ex).signature (u.map (plusLo X (routeTyping X) ex))
      (v.map (plusLo X (routeTyping X) ex))}
    (he : plusIslandOf X (routeTyping X) ex (kitCoreTable X) l u v = some e) :
    ∃ i, plusIslandEx X (routeTyping X) ex i = ⟨_, _, e⟩ := by
  refine plusIslandEx_of_mem X (routeTyping X) ex (List.mem_append_right _ ?_)
  rw [plusRouteLocalsL_route]
  exact List.mem_filterMap.mpr ⟨_, hl, by simp only [he, Option.map_some]⟩

/-! ## The words of the leaves and the leaf entries -/

/-- **The words of the leaves**: the word `W.take n` of every readout key `.flip l W n` of `ex`. -/
def plusIslandZs : List Word :=
  ex.filterMap fun k => match k with
    | .flip _ W n => some (W.take n)
    | _ => none

theorem mem_plusIslandZs {l : ℕ} {W : Word} {n : ℕ} (h : PlusKey.flip l W n ∈ ex) : W.take n ∈ plusIslandZs ex :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- The leaf entries of the island cores of the route on the words of the leaves, read in `D⁺`, at the typing of the
route. -/
def plusRouteLeavesK : List (PlusExprS X (routeTyping X) ex) :=
  (coreLeafEntries (𝕋) (𝕋).islandLabel (plusIslandZs ex)).filterMap fun p =>
    (plusIslandOf X (routeTyping X) ex (kitCoreTable X) p.1 p.2.1 p.2.2).map fun e => ⟨_, _, e⟩

open Classical in
/-- **The leaf entries of the island cores of the route on the words of the leaves, read in `D⁺`**, at the typing of
the route; none at any other typing. -/
def plusRouteLeavesL : List (PlusExprS X R ex) :=
  if h : R = routeTyping X then by subst h; exact plusRouteLeavesK X ex else []

open Classical in
theorem plusRouteLeavesL_route : plusRouteLeavesL X (routeTyping X) ex = plusRouteLeavesK X ex := by
  unfold plusRouteLeavesL
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

/-- **An entry of the island cores of the route read in `D⁺` at a listed leaf entry is listed**, at the typing of the
route. -/
theorem mem_plusRouteLeavesL {l : ℕ} {u v : Word}
    (hl : (l, u, v) ∈ coreLeafEntries (𝕋) (𝕋).islandLabel (plusIslandZs ex))
    {e : OExpr (plusRD X (routeTyping X) ex).signature (u.map (plusLo X (routeTyping X) ex))
      (v.map (plusLo X (routeTyping X) ex))}
    (he : plusIslandOf X (routeTyping X) ex (kitCoreTable X) l u v = some e) :
    (⟨_, _, e⟩ : PlusExprS X (routeTyping X) ex) ∈ plusRouteLeavesL X (routeTyping X) ex := by
  rw [plusRouteLeavesL_route]
  exact List.mem_filterMap.mpr ⟨_, hl, by simp only [he, Option.map_some]⟩

/-! ## The bounds -/

/-- **The bound of the words of the coupons of `D⁺`.** -/
def plusCouponWordK : ℕ :=
  Finset.univ.sup fun k : Fin (plusRD X R ex).signature.coupons =>
    ((plusRD X R ex).signature.input k).length + ((plusRD X R ex).signature.output k).length

theorem plusCouponWordK_le (k : Fin (plusRD X R ex).signature.coupons) :
    ((plusRD X R ex).signature.input k).length ≤ plusCouponWordK X R ex ∧
      ((plusRD X R ex).signature.output k).length ≤ plusCouponWordK X R ex := by
  have : ((plusRD X R ex).signature.input k).length + ((plusRD X R ex).signature.output k).length ≤
      plusCouponWordK X R ex :=
    Finset.le_sup (f := fun k : Fin (plusRD X R ex).signature.coupons =>
      ((plusRD X R ex).signature.input k).length + ((plusRD X R ex).signature.output k).length) (Finset.mem_univ k)
  constructor <;> omega

/-- **The bound of the ports**: the bound of the island cores on the words of the leaves, and the lengths of the words
of the local expressions, of the leaf entries and of the coupons of `D⁺`. -/
def plusIslandK : ℕ :=
  coreK (plusIslandZs ex) + ((plusIslandExL X R ex).map fun E => E.1.length + E.2.1.length).sum +
    ((plusRouteLeavesL X R ex).map fun E => E.1.length + E.2.1.length).sum + plusCouponWordK X R ex

theorem coreK_le_plusIslandK : coreK (plusIslandZs ex) ≤ plusIslandK X R ex := by
  unfold plusIslandK
  omega

theorem plusIslandK_ex {E : PlusExprS X R ex} (h : E ∈ plusIslandExL X R ex) :
    E.1.length ≤ plusIslandK X R ex ∧ E.2.1.length ≤ plusIslandK X R ex := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun E : PlusExprS X R ex => E.1.length + E.2.1.length) h)
  unfold plusIslandK
  constructor <;> omega

theorem plusIslandK_leaf {E : PlusExprS X R ex} (h : E ∈ plusRouteLeavesL X R ex) :
    E.1.length ≤ plusIslandK X R ex ∧ E.2.1.length ≤ plusIslandK X R ex := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun E : PlusExprS X R ex => E.1.length + E.2.1.length) h)
  unfold plusIslandK
  constructor <;> omega

theorem plusIslandK_coupon (k : Fin (plusRD X R ex).signature.coupons) :
    ((plusRD X R ex).signature.input k).length ≤ plusIslandK X R ex ∧
      ((plusRD X R ex).signature.output k).length ≤ plusIslandK X R ex := by
  have := plusCouponWordK_le X R ex k
  unfold plusIslandK
  constructor <;> omega

/-- **The caps of every expansion of `D⁺` have bounded size at the words of bounded length**, uniformly in the rail
and the table. -/
theorem exists_plusCapBound (N : ℕ) : ∃ M : ℕ, ∀ (rail : Letter → Bool)
    (t : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (w : Word) (e : OExpr (plusRD X R ex).signature ((WordNode.dualWord w ++ w).map (plusLo X R ex)) []),
    w.length ≤ N → ((plusCore X R ex).routeExpansion 𝐟 𝐜 rail t).cap w = some e → Expr.exprSize e ≤ M := by
  obtain ⟨M₁, h₁⟩ := exists_exprSize_datumCap_le (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (fun _ _ _ => none) N
  obtain ⟨M₂, h₂⟩ := exists_exprSize_wordCap_le (plusLo X R ex)
    (letterCapOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)))
    (fun a => by simp only [letterCapOf, exprSize_castTarget, exprSize_castSource, Expr.exprSize]) N
  refine ⟨max M₁ M₂, fun rail t w e hw he => ?_⟩
  have he' : wordCapAt (plusLo X R ex) (letterCapOf (plusLo X R ex)
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))) rail w = e := Option.some.inj he
  subst he'
  unfold wordCapAt
  split_ifs
  · exact le_max_of_le_right (h₂ w hw)
  · exact le_max_of_le_left (h₁ w _ hw rfl)

/-- The bound of the caps of the expansions of `D⁺` at the words of the length of the coupons. -/
def plusCapK : ℕ := (exists_plusCapBound X R ex (plusCouponWordK X R ex)).choose

theorem plusCapK_spec (rail : Letter → Bool)
    (t : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (w : Word) (e : OExpr (plusRD X R ex).signature ((WordNode.dualWord w ++ w).map (plusLo X R ex)) [])
    (hw : w.length ≤ plusCouponWordK X R ex) (he : ((plusCore X R ex).routeExpansion 𝐟 𝐜 rail t).cap w = some e) :
    Expr.exprSize e ≤ plusCapK X R ex :=
  (exists_plusCapBound X R ex (plusCouponWordK X R ex)).choose_spec rail t w e hw he

/-- The bound of the sizes and input lengths of the leaf entries. -/
def plusLeafSizeK : ℕ := ((plusRouteLeavesL X R ex).map fun E => Expr.exprSize E.2.2 + E.1.length).sum

theorem plusLeafSizeK_le {E : PlusExprS X R ex} (h : E ∈ plusRouteLeavesL X R ex) :
    Expr.exprSize E.2.2 + E.1.length ≤ plusLeafSizeK X R ex :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun E : PlusExprS X R ex => Expr.exprSize E.2.2 + E.1.length) h)

/-! ## The leaf expressions -/

/-- **The bound of the sizes of the leaf expressions.** -/
def plusIslandFxN : ℕ := plusLeafSizeK X R ex + plusCapK X R ex + 5 * plusCouponWordK X R ex + 19

theorem finite_plusIslandFx :
    {E : PlusExprS X R ex | Expr.exprSize E.2.2 ≤ plusIslandFxN X R ex}.Finite :=
  finite_exprSize_le (plusIslandFxN X R ex)

/-- The number of the leaf expressions. -/
def plusIslandFxM : ℕ := (exists_fin_enum (finite_plusIslandFx X R ex)).choose

/-- **The leaf expressions of the island evaluation of `D⁺`**: the expressions of size at most `plusIslandFxN`,
enumerated. -/
def plusIslandFx : Fin (plusIslandFxM X R ex) → Σ u v, OExpr (plusRD X R ex).signature u v :=
  (exists_fin_enum (finite_plusIslandFx X R ex)).choose_spec.choose

theorem plusIslandFx_of_size {E : PlusExprS X R ex} (h : Expr.exprSize E.2.2 ≤ plusIslandFxN X R ex) :
    ∃ i, plusIslandFx X R ex i = E :=
  (exists_fin_enum (finite_plusIslandFx X R ex)).choose_spec.choose_spec E h

/-- **Every expansion of a leaf node with tied leg words is a leaf expression**, over every
expansion of `D⁺`, at every rail and every word program, whose leaf entries are the listed leaf entries. -/
theorem plusIslandFx_mem (rail : Letter → Bool)
    (t : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (leafL : ℕ → Bool)
    (htab : ∀ (l : ℕ) (us vs : Word)
      (e : OExpr (plusRD X R ex).signature (us.map (plusLo X R ex)) (vs.map (plusLo X R ex))),
      leafL l = true → t l us vs = some e → (⟨_, _, e⟩ : PlusExprS X R ex) ∈ plusRouteLeavesL X R ex)
    (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (htie : LeafTie ws c) (hc : isLeafC leafL c = true)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars ((plusCore X R ex).routeExpansion 𝐟 𝐜 rail t) ws c = some (E, ps)) :
    ∃ i, plusIslandFx X R ex i = E := by
  refine plusIslandFx_of_size X R ex ?_
  unfold plusIslandFxN
  rcases isLeafC_cases hc with ⟨l, s, t', rfl, hl⟩ | ⟨w₀, ds, ds', i, e, w₁, s, t', r, ls₁, ls₂, k, l, rfl, hl⟩
  · obtain ⟨e₀, he₀, rfl, -, -⟩ := expandVars_table_size hE
    have h₁ := plusLeafSizeK_le X R ex (htab l _ _ e₀ hl he₀)
    exact le_trans (le_trans (Nat.le_add_right _ _) h₁) (by omega)
  · obtain ⟨e₀, he₀, ec, hec, hds, hsize⟩ := exprSize_decLeaf_le htie hE
    have h₁ := plusLeafSizeK_le X R ex (htab l _ _ e₀ hl he₀)
    rw [List.length_map] at h₁
    obtain ⟨h₃, h₄⟩ := plusCouponWordK_le X R ex k
    have h₂ := plusCapK_spec X R ex rail t _ ec (hds.trans h₄) hec
    have key : ∀ a b c d A B Kc : ℕ, a ≤ A → b ≤ B → c ≤ Kc → d ≤ Kc →
        a + b + 2 * c + 3 * d + 19 ≤ A + B + 5 * Kc + 19 := by
      intros
      omega
    exact le_trans hsize (key _ _ _ _ _ _ _ h₁ h₂ h₃ h₄)

/-! ## The gate family -/

/-- **The labelling of a gate of the strips of `D⁺` consistent at every lift at a coupon matrix `m`**: of top label `1`,
consistent at every lift, and the only labelling consistent there. -/
def PlusGateLabelsSpec (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) (a : Fin (plusRD X R ex).letters)
    (Q : List (Fin (plusRD X R ex).letters))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusStripGate X R ex a Q)) : Prop :=
  Expr.top (plusStripGate X R ex a Q) ℓ = 1 ∧ ∀ ρ : Equiv.Perm (ClassVariant D DL DR C),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) m (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusStripGate X R ex a Q) ℓ ∧
    ∀ ℓ', (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) m (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusStripGate X R ex a Q) ℓ' → ℓ' = ℓ

/-- The gates of the strips of `D⁺` have no readers. -/
theorem plusStripGate_forcedTrue (a : Fin (plusRD X R ex).letters) (Q : List (Fin (plusRD X R ex).letters)) :
    SymPlGH.Record.Direct.ForcedBy (fun _ => True) (plusStripGate X R ex a Q) :=
  forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q

open Classical in
/-- **The labels of the gates of the strips of `D⁺` at a coupon matrix `m`**: the labelling of top label `1`
consistent at every lift, and the only one, when there is one; the labels `1` otherwise. -/
def plusGateLabelsAt (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) (a : Fin (plusRD X R ex).letters)
    (Q : List (Fin (plusRD X R ex).letters)) :
    Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusStripGate X R ex a Q) :=
  if h : ∃ ℓ, PlusGateLabelsSpec X R ex m a Q ℓ then h.choose
  else forcedOnes (𝐫𝐝) (plusStripGate X R ex a Q) (plusStripGate_forcedTrue X R ex a Q)

/-- **The labels of the gates are the labelling consistent at every lift**, when there is one. -/
theorem plusGateLabelsAt_spec (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) (a : Fin (plusRD X R ex).letters)
    (Q : List (Fin (plusRD X R ex).letters)) (h : ∃ ℓ, PlusGateLabelsSpec X R ex m a Q ℓ) :
    PlusGateLabelsSpec X R ex m a Q (plusGateLabelsAt X R ex m a Q) := by
  unfold plusGateLabelsAt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-! ## The bank of the probe rows of the islands -/

/-- **The family is a bank of the probe rows at the lifts at the coupon matrix `m`** at the input words of at most
`N` letters. -/
def PlusProbeFamily.BankL (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) (N : ℕ) (B : PlusProbeFamily X R ex) :
    Prop :=
  ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature u v)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e), u.length ≤ N →
    ∀ (h : (plusTDatum X R ex).Perms) (s : Equiv.Perm (ClassVariant D DL DR C)) (sv : SelWord (plusTDatum X R ex))
      (ev : sv.letters = (𝐓𝐋𝐔).word v (leftLift (𝐓𝐋𝐔).σ v ρ)),
    (∀ x ∈ sv, (plusML X R ex).isLine x.1) → ∀ c : Fin (plusML X R ex).blocks,
    InLinesP B.2.1 ((plusMLs X R ex).mrow ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) m (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ u ρ * s) ρ e ℓ h s) sv ev c)

theorem plusIslandFamily_exists (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) (N : ℕ) :
    ∃ B : PlusProbeFamily X R ex, B.Laws ∧
      ((𝐓𝐋𝐔).ProbeRowBankL m (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) N →
        B.BankL X R ex m N) := by
  by_cases hB : (𝐓𝐋𝐔).ProbeRowBankL m (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) N
  · obtain ⟨nb, brep, bword, bleft, bcol, hne, hsupp, hbank⟩ := hB
    exact ⟨⟨nb, brep, bword, bleft, bcol⟩, ⟨hne, hsupp⟩, fun _ => hbank⟩
  · exact ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩, ⟨fun r => r.elim0, fun r => r.elim0⟩,
      fun h => (hB h).elim⟩

/-- **The bank of the probe rows of the islands at a coupon matrix `m`**, at the input words of at most
`plusIslandK + 2` letters, chosen once. -/
def plusIslandBankAt (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) : PlusProbeFamily X R ex :=
  (plusIslandFamily_exists X R ex m (plusIslandK X R ex + 2)).choose

theorem plusIslandBankAt_laws (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜)) :
    (plusIslandBankAt X R ex m).Laws :=
  (plusIslandFamily_exists X R ex m (plusIslandK X R ex + 2)).choose_spec.1

/-- **The bank of the probe rows of the islands holds the probe rows at the lifts** at the input words of at most
`plusIslandK + 2` letters, when such a bank exists. -/
theorem plusIslandBankAt_bank (m : type_of% (routeMat (plusCore X R ex) 𝐟 𝐜))
    (hB : (𝐓𝐋𝐔).ProbeRowBankL m (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex)
      (plusIslandK X R ex + 2)) :
    (plusIslandBankAt X R ex m).BankL X R ex m (plusIslandK X R ex + 2) :=
  (plusIslandFamily_exists X R ex m (plusIslandK X R ex + 2)).choose_spec.2 hB

end Route

end SymPlGH.Paper.Section14Record
