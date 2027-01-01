module

public import SymPlGH.Even.Direct.Route.RouteShapeIslands
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCoupons

/-!
# The core coupons of the owner recipes from their shapes

Lemma 14.37 (the island cores), Lemmas 14.22, 14.23 and 14.34.

Every owner recipe with a shape of the route (`RouteRecipeShape`) has its core coupons inside its islands
(`Expr.CoreCouponsIn`) for every core test whose labels are of list `1` and are neither old labels nor the transport
label (`RouteRecipeShape.coreCouponsIn`): the completed owners, the junctions and the current cups have no core coupon;
the owner of a retired island is its vacuum, no core coupon, followed by its enlarged recipe, an island core
(`shapeIsland_islandJE`); the ungluing keeps the core coupons of the owner it unglues inside its islands; and the fusion
keeps those of the owners of its disk, its own coupons, the coupons of the disk, the vacua of its factors, the
transports and the adjoint products, being no core coupons
(`ReplayTable.FoldedExtraction.fusedOwner_coreCouponsIn`).

At the route the core test is that of the island core labels of every kind, and the owners of a state with the shapes
of the route, and of its respelled state, have their core coupons inside their islands (`routeCoreCouponsIn`,
`routeCoreCouponsIn_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The pieces of the fusion -/

section Pieces

variable {coreL closeL : ℕ → Bool}

/-- An island core passes the island test. -/
theorem isIslandR_of_islandCoreR {localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}
    {e : SymPlGH.Record.Direct.Expr} (h : IslandCoreR closeL localL stripL leafL decOK e) :
    isIslandR closeL e = true := by
  cases e with
  | comp f U =>
    cases f with
    | coupon l s t => exact h.1
    | _ => exact False.elim h
  | _ => exact False.elim h

/-- Identity expressions have their core coupons in place. -/
theorem coreCouponsIn_idsE (e₀ : ℕ) : ∀ as : List ℕ, Expr.CoreCouponsIn coreL closeL (idsE e₀ as)
  | [] => trivial
  | _ :: as => ⟨trivial, coreCouponsIn_idsE e₀ as⟩

/-- A bend has its core coupons in place when its body does. -/
theorem coreCouponsIn_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : SymPlGH.Record.Direct.Expr}
    (hβ : Expr.CoreCouponsIn coreL closeL β) : Expr.CoreCouponsIn coreL closeL (bendE e₀ s₁ is os β) :=
  Or.inr ⟨⟨coreCouponsIn_idsE e₀ is, hβ⟩, trivial, coreCouponsIn_idsE e₀ os⟩

/-- An input bend has its core coupons in place when its body does. -/
theorem coreCouponsIn_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : SymPlGH.Record.Direct.Expr}
    (hg : Expr.CoreCouponsIn coreL closeL g) : Expr.CoreCouponsIn coreL closeL (bendInE e₀ c d us g) :=
  Or.inr ⟨⟨coreCouponsIn_idsE e₀ us, trivial⟩, hg, trivial⟩

/-- An output bend has its core coupons in place when its body does. -/
theorem coreCouponsIn_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : SymPlGH.Record.Direct.Expr}
    (hf : Expr.CoreCouponsIn coreL closeL f) : Expr.CoreCouponsIn coreL closeL (bendOutE e₀ c d vs f) :=
  Or.inr ⟨⟨trivial, hf⟩, trivial, coreCouponsIn_idsE e₀ vs⟩

/-- Rotating past has its core coupons in place when its parts do. -/
theorem coreCouponsIn_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    (hT : Expr.CoreCouponsIn coreL closeL T) (hJ : Expr.CoreCouponsIn coreL closeL J) :
    Expr.CoreCouponsIn coreL closeL (rotPastE e₀ a a' us rs T J) :=
  Or.inr ⟨Or.inr ⟨Or.inr ⟨⟨coreCouponsIn_idsE e₀ us, trivial⟩, hT, trivial⟩, trivial, hJ, trivial⟩,
    trivial, coreCouponsIn_idsE e₀ rs, trivial⟩

/-- Capping has its core coupons in place when its body does. -/
theorem coreCouponsIn_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr}
    (hJ : Expr.CoreCouponsIn coreL closeL J) : Expr.CoreCouponsIn coreL closeL (capAtE e₀ a' ls rs J) :=
  Or.inr ⟨hJ, coreCouponsIn_idsE e₀ ls, trivial, coreCouponsIn_idsE e₀ rs⟩

/-- The transition has its core coupons in place when the transport is not a core label. -/
theorem coreCouponsIn_tauE {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hcTr : coreL T.transportLabel = false)
    {e₀ x a b c m c' m' : ℕ} : Expr.CoreCouponsIn coreL closeL (T.tauE e₀ x a b c m c' m') :=
  coreCouponsIn_bendOutE (coreCouponsIn_bendInE hcTr)

/-- The current split has its core coupons in place when its label is not a core label. -/
theorem coreCouponsIn_currentSplitE {e₀ c s₁ pw l r lab : ℕ} (hlab : coreL lab = false) :
    Expr.CoreCouponsIn coreL closeL (ReplayTable.currentSplitE e₀ c s₁ pw l r lab) :=
  coreCouponsIn_bendE hlab

end Pieces

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {coreL closeL : ℕ → Bool}

/-- The optional identity has its core coupons in place. -/
theorem coreCouponsIn_idOpt (o : Option ℕ) : Expr.CoreCouponsIn coreL closeL (X.idOpt F o) := by
  cases o <;> trivial

/-- The optional vacuum expression has its core coupons in place. -/
theorem coreCouponsIn_vexprE (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : Expr.CoreCouponsIn coreL closeL (X.vexprE F o) := by
  cases o with
  | none => trivial
  | some ω => exact hcOld ω (T.vacuaOld s ω (h ω rfl))

/-- The optional transition has its core coupons in place. -/
theorem coreCouponsIn_tauOpt (hcTr : coreL T.transportLabel = false) (x : ℕ) (o : Option ℕ) :
    Expr.CoreCouponsIn coreL closeL (X.tauOpt F ws x o) := by
  cases o with
  | none => trivial
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      trivial
    · rw [X.tauOpt_of_ne hE]
      exact coreCouponsIn_tauE T hcTr

/-- The pair transition has its core coupons in place. -/
theorem coreCouponsIn_pairTransE (hcTr : coreL T.transportLabel = false) (x : ℕ) (fb fa : Option ℕ) :
    Expr.CoreCouponsIn coreL closeL (X.pairTransE F ws x fb fa) :=
  Or.inr ⟨⟨X.coreCouponsIn_idOpt _, X.coreCouponsIn_tauOpt hcTr x _⟩,
    X.coreCouponsIn_tauOpt hcTr x _, X.coreCouponsIn_idOpt _⟩

/-- Joining a vacuum has its core coupons in place. -/
theorem coreCouponsIn_vjoinE (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (ω : ℕ) (o : Option ℕ) :
    Expr.CoreCouponsIn coreL closeL (X.vjoinE F ω o) := by
  cases o with
  | none => exact X.coreCouponsIn_idOpt (some ω)
  | some ω₂ => exact coreCouponsIn_currentSplitE (hcOld _ (X.productAdjointOld _ _).1)

/-- Prepending a vacuum has its core coupons in place. -/
theorem coreCouponsIn_vprependE (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (hcTr : coreL T.transportLabel = false)
    (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    Expr.CoreCouponsIn coreL closeL (X.vprependE F ws o s fb fa) := by
  cases o with
  | none => exact ⟨X.coreCouponsIn_idOpt _, X.coreCouponsIn_idOpt _⟩
  | some ω =>
    cases s with
    | true => exact ⟨X.coreCouponsIn_vjoinE hcOld ω _, X.coreCouponsIn_idOpt _⟩
    | false =>
      exact Or.inr ⟨⟨X.coreCouponsIn_idOpt _, X.coreCouponsIn_vjoinE hcOld ω _⟩,
        X.coreCouponsIn_tauOpt hcTr _ _, X.coreCouponsIn_idOpt _⟩

/-- The vacuum normal form has its core coupons in place. -/
theorem coreCouponsIn_vnormE (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (hcTr : coreL T.transportLabel = false) :
    ∀ fs : List (Option ℕ × Bool), Expr.CoreCouponsIn coreL closeL (X.vnormE F ws fs)
  | [] => trivial
  | (_, _) :: fs => Or.inr ⟨X.coreCouponsIn_vprependE hcOld hcTr _ _ _ _,
      X.coreCouponsIn_idOpt _, coreCouponsIn_vnormE hcOld hcTr fs⟩

variable {pa : ℕ × Bool → ℕ}

/-- Rotating a payload keeps its core coupons in place. -/
theorem coreCouponsIn_rotPay (hcTr : coreL T.transportLabel = false) (p : ℕ × Bool) (rest : List (ℕ × Bool))
    {pay : NFPay K} (h : Expr.CoreCouponsIn coreL closeL pay.map) :
    Expr.CoreCouponsIn coreL closeL (X.rotPay F ws pa p rest pay).map :=
  coreCouponsIn_rotPastE (X.coreCouponsIn_pairTransE hcTr _ _ _) h

omit [Field K] [StarRing K] in
/-- Capping a payload keeps its core coupons in place. -/
theorem coreCouponsIn_capNFPay (q' : ℕ × Bool) (L R : List (ℕ × Bool)) {pay : NFPay K}
    (h : Expr.CoreCouponsIn coreL closeL pay.map) : Expr.CoreCouponsIn coreL closeL (capNFPay F pa q' L R pay).map :=
  coreCouponsIn_capAtE h

/-- The tensor of payloads keeps their core coupons in place. -/
theorem coreCouponsIn_tensorPay (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (hcTr : coreL T.transportLabel = false)
    {pay₁ pay₂ : NFPay K} (h₁ : Expr.CoreCouponsIn coreL closeL pay₁.map)
    (h₂ : Expr.CoreCouponsIn coreL closeL pay₂.map) :
    Expr.CoreCouponsIn coreL closeL (X.tensorPay F ws pay₁ pay₂).map :=
  Or.inr ⟨X.coreCouponsIn_vnormE hcOld hcTr _, h₁, h₂⟩

variable (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (hcTr : coreL T.transportLabel = false)
include hcOld hcTr

omit hcOld in
/-- Iterated rotation keeps the core coupons in place. -/
theorem coreCouponsIn_rotKNF : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), Expr.CoreCouponsIn coreL closeL x.2.map →
    Expr.CoreCouponsIn coreL closeL (X.rotKNF F ws pa k x).2.map
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    exact coreCouponsIn_rotKNF k _ (X.coreCouponsIn_rotPay hcTr p row h)

/-- Fusion keeps the core coupons in place. -/
theorem coreCouponsIn_fuseNF (p : ℕ × Bool) {x y : List (ℕ × Bool) × NFPay K}
    (hx : Expr.CoreCouponsIn coreL closeL x.2.map) (hy : Expr.CoreCouponsIn coreL closeL y.2.map) :
    Expr.CoreCouponsIn coreL closeL (X.fuseNF F ws pa p x y).2.map :=
  coreCouponsIn_capNFPay _ _ _ (X.coreCouponsIn_tensorPay hcOld hcTr
    (X.coreCouponsIn_rotKNF hcTr _ y hy) (X.coreCouponsIn_rotKNF hcTr _ x hx))

omit hcOld in
/-- Capping a loop keeps the core coupons in place. -/
theorem coreCouponsIn_capLoopNF (p : ℕ × Bool) {x : List (ℕ × Bool) × NFPay K}
    (hx : Expr.CoreCouponsIn coreL closeL x.2.map) : Expr.CoreCouponsIn coreL closeL (X.capLoopNF F ws pa p x).2.map :=
  coreCouponsIn_capNFPay _ _ _ (X.coreCouponsIn_rotKNF hcTr _ x hx)

/-- An elimination step keeps the core coupons in place. -/
theorem coreCouponsIn_elimStepNF {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, Expr.CoreCouponsIn coreL closeL x.2.map) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, Expr.CoreCouponsIn coreL closeL x.2.map := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,-,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact X.coreCouponsIn_fuseNF hcOld hcTr p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,-,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact X.coreCouponsIn_capLoopNF hcTr p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- Elimination keeps the core coupons in place. -/
theorem coreCouponsIn_eliminateNF :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, Expr.CoreCouponsIn coreL closeL x.2.map) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, Expr.CoreCouponsIn coreL closeL x.2.map
  | 0, _, h => h
  | k + 1, _, h => coreCouponsIn_eliminateNF k _ (X.coreCouponsIn_elimStepNF hcOld hcTr h)

/-- Closing the nodes keeps the core coupons in place. -/
theorem coreCouponsIn_closeNF : ∀ nodes : List (List (ℕ × Bool) × NFPay K),
    (∀ x ∈ nodes, Expr.CoreCouponsIn coreL closeL x.2.map) →
      Expr.CoreCouponsIn coreL closeL (X.closeNF F ws nodes).2.map
  | [], _ => trivial
  | x :: xs, h => X.coreCouponsIn_tensorPay hcOld hcTr (h x List.mem_cons_self)
      (coreCouponsIn_closeNF xs fun y hy => h y (List.mem_cons_of_mem _ hy))

omit hcTr in
/-- The owner recipe of an admissible payload has its core coupons in place. -/
theorem coreCouponsIn_ownerRecipe {pay : NFPay K} (hb : T.FactorOK true pay.fb) (ha : T.FactorOK false pay.fa)
    (h : Expr.CoreCouponsIn coreL closeL pay.map) : Expr.CoreCouponsIn coreL closeL (X.ownerRecipe F pay) :=
  Or.inr ⟨⟨X.coreCouponsIn_vexprE hcOld hb, X.coreCouponsIn_vexprE hcOld ha⟩, h⟩

end ReplayTable.FoldedExtraction

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {coreL closeL : ℕ → Bool}

/-- The second part of a factor split keeps the core coupons in place. -/
theorem coreCouponsIn_factorSplit {e : SymPlGH.Record.Direct.Expr} (h : Expr.CoreCouponsIn coreL closeL e) :
    Expr.CoreCouponsIn coreL closeL (factorSplit e).2 := by
  cases e with
  | coupon l x y => trivial
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion with its core coupons inside its islands**: a coupon is no core coupon, a
vacuum has none, an owner keeps those of its map, its first arm a juxtaposition. -/
theorem coreCouponsIn_initPay {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ}
    (hcoup : ∀ l, v.1 = .inl l → l ∉ T.vacua true → l ∉ T.vacua false → coreL l = false)
    (hrec : ∀ recipe, v.1 = .inr recipe → Expr.CoreCouponsIn coreL closeL recipe) :
    Expr.CoreCouponsIn coreL closeL (initPay T F pa rowAddr i v).map := by
  obtain ⟨kind, ports⟩ := v
  cases kind with
  | inl l =>
    by_cases ht : l ∈ T.vacua true
    · simp [initPay, ht, Expr.CoreCouponsIn]
    · by_cases hf : l ∈ T.vacua false
      · simp [initPay, ht, hf, Expr.CoreCouponsIn]
      · simpa [initPay, ht, hf, Expr.CoreCouponsIn] using hcoup l rfl ht hf
  | inr r =>
    have hI := hrec r rfl
    cases r with
    | comp f J₀ =>
      cases f with
      | tensor vb va =>
        have hI' := hI.resolve_left (by simp [isIslandR])
        exact Or.inr ⟨⟨coreCouponsIn_factorSplit hI'.1.1, coreCouponsIn_factorSplit hI'.1.2⟩, hI'.2⟩
      | coupon l s t => exact hI
      | identity _ => exact hI
      | cup _ => exact hI
      | cap _ => exact hI
      | comp _ _ => exact hI
    | coupon l s t => exact hI
    | identity _ => exact hI
    | cup _ => exact hI
    | cap _ => exact hI
    | tensor _ _ => exact hI

variable (T) in
/-- **The fused owner of a disk has its core coupons inside its islands** (Lemmas 14.23 and 14.37) when the owners of
its disk have them and its coupon nodes are no core coupons: the fusion keeps the maps of the nodes whole, and its own
coupons, the vacua of its factors, the transports and the adjoint products, are old. -/
theorem fusedOwner_coreCouponsIn (X : T.FoldedExtraction) (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (hcOld : ∀ l ∈ T.oldLabels, coreL l = false) (hcTr : coreL T.transportLabel = false)
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∉ T.vacua true → l ∉ T.vacua false → coreL l = false)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → Expr.CoreCouponsIn coreL closeL recipe)
    (hb : T.FactorOK true (X.fusedNode m O IO Bd).2.fb) (ha : T.FactorOK false (X.fusedNode m O IO Bd).2.fa) :
    Expr.CoreCouponsIn coreL closeL (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) := by
  have start : ∀ x ∈ X.fuseStart m O IO Bd, Expr.CoreCouponsIn coreL closeL x.2.map := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact coreCouponsIn_initPay (hcoup _ hvO) (hrec _ hvO)
  have closed := X.coreCouponsIn_closeNF (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd) hcOld hcTr _
    (X.coreCouponsIn_eliminateNF (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd)
      (pa := X.fusePA m O IO Bd) hcOld hcTr IO.length _ start)
  exact X.coreCouponsIn_ownerRecipe hcOld hb ha (X.coreCouponsIn_rotKNF (F := X.fuseF m O IO Bd)
    (ws := m.1 ++ X.fuseMoreOf m O IO Bd) (pa := X.fusePA m O IO Bd) hcTr _ _ closed)

end ReplayTable.FoldedExtraction

/-! ## The shapes -/

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {closeL localL stripL leafL coreL : ℕ → Bool}

/-- A label that is not of list one is not a core label. -/
theorem coreL_false_of_listOne (hc1 : ∀ l, coreL l = true → listOne l = true) {l : ℕ} (h : listOne l = false) :
    coreL l = false := by
  cases hc : coreL l
  · rfl
  · rw [hc1 l hc] at h
    cases h

/-- A recipe of occurrences, identities and caps has no core coupon when the core labels are of list `1`. -/
theorem noCloseCoupon_of_occTree_one (hc1 : ∀ l, coreL l = true → listOne l = true) :
    ∀ {r : SymPlGH.Record.Direct.Expr}, r.OccTreeShape listOne decoder → NoCloseCoupon coreL r
  | .coupon _ _ _, h => coreL_false_of_listOne hc1 h.1
  | .identity _, _ => trivial
  | .cup _, h => h.elim
  | .cap _, _ => trivial
  | .comp _ _, h => ⟨noCloseCoupon_of_occTree_one hc1 h.1, noCloseCoupon_of_occTree_one hc1 h.2⟩
  | .tensor _ _, h => ⟨noCloseCoupon_of_occTree_one hc1 h.1, noCloseCoupon_of_occTree_one hc1 h.2⟩

/-- **Every owner recipe with a shape of the route has its core coupons inside its islands**
(Lemmas 14.22, 14.23 and 14.37) for every core test whose labels are of list `1` and are neither old labels nor the
transport label. -/
theorem RouteRecipeShape.coreCouponsIn (F : IslandLabelFacts T closeL localL stripL leafL listOne)
    (hc1 : ∀ l, coreL l = true → listOne l = true) (hcOld : ∀ l ∈ T.oldLabels, coreL l = false)
    (hcTr : coreL T.transportLabel = false) :
    ∀ {r : SymPlGH.Record.Direct.Expr}, RouteRecipeShape T X listOne decoder r →
      Expr.CoreCouponsIn coreL closeL r := by
  intro r h
  induction h with
  | occTree hs => exact Expr.coreCouponsIn_of_noCoupon (noCloseCoupon_of_occTree_one hc1 hs)
  | island s e ω src tgt ta ea ws ad N chartL gs hω hgs hne hch =>
    have hV : NoCloseCoupon coreL (islandVacua s e (.coupon ω src tgt)) := by
      cases s
      · exact ⟨trivial, coreL_false_of_listOne hc1 hω⟩
      · exact ⟨coreL_false_of_listOne hc1 hω, trivial⟩
    exact Expr.coreCouponsIn_owner hV (isIslandR_of_islandCoreR
      (shapeIsland_islandJE (ta := ta) (ea := ea) (ws := ws) (ad := ad) (N := N) F s hgs hne hch))
  | junction e₀ w => exact Or.inr ⟨⟨trivial, trivial⟩, trivial⟩
  | unglueLast _ hκ ih =>
    have ih' := ih.resolve_left (by simp [isIslandR])
    exact Or.inr ⟨⟨ih'.1.1, trivial⟩, ih'.2,
      Expr.coreCouponsIn_of_noCoupon (noCloseCoupon_cupSnake (hcOld _ hκ))⟩
  | unglueFirst _ hκ ih =>
    have ih' := ih.resolve_left (by simp [isIslandR])
    exact Or.inr ⟨⟨trivial, ih'.1.2⟩,
      Expr.coreCouponsIn_of_noCoupon (noCloseCoupon_cupSnake (hcOld _ hκ)), ih'.2⟩
  | fused m O IO Bd hcoup _ hb ha _ ih =>
    exact ReplayTable.FoldedExtraction.fusedOwner_coreCouponsIn T X m O IO Bd hcOld hcTr
      (fun v hv l hl _ _ => coreL_false_of_listOne hc1 (hcoup v hv l hl)) ih hb ha

end Shapes

/-! ## The route -/

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end Route

end SymPlGH.Record.Direct
