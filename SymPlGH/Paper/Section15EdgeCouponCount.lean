module

public import SymPlGH.Paper.Section15EdgeScaling
public import SymPlGH.Evaluation.Odd.Record.LegsX.CompiledSupportSys

/-!
# The number of edge coupons of the compiled record

Lemma 15.7 (each edge is replaced by one coupon `U`), Lemma 15.18.

The count of the coupons of a set (`Expr.couponCountOf`) is kept by the casts of words, the readers, the embedding
of a signature and the leg expansion, and it vanishes on cap systems when the set has no coupon with empty output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- The count of the coupons of a set is kept along heterogeneous equality of expressions. -/
theorem couponCountOf_heq (K : Fin S.coupons → Prop) [DecidablePred K] {u v u' v' : List (Fin n)}
    (hu : u = u') (hv : v = v') {e : Expr S u v} {e' : Expr S u' v'} (h : HEq e e') :
    couponCountOf K e = couponCountOf K e' := by
  subst hu hv
  cases h
  rfl

/-- The count of the coupons of a set does not depend on the decision procedure, and only on the set up to
equivalence. -/
theorem couponCountOf_congr (K K' : Fin S.coupons → Prop) [DecidablePred K] [DecidablePred K']
    (hK : ∀ k, K k ↔ K' k) : ∀ {u v : List (Fin n)} (e : Expr S u v), couponCountOf K e = couponCountOf K' e
  | _, _, .coupon k => by simp only [couponCountOf, hK k]
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [couponCountOf, couponCountOf_congr K K' hK f, couponCountOf_congr K K' hK g]
  | _, _, .tensor f g => by
    simp only [couponCountOf, couponCountOf_congr K K' hK f, couponCountOf_congr K K' hK g]

theorem couponCountOf_castExpr (K : Fin S.coupons → Prop) [DecidablePred K] {u v u' v' : List (Fin n)}
    (hu : u = u') (hv : v = v') (e : Expr S u v) : couponCountOf K (castExpr hu hv e) = couponCountOf K e := by
  subst hu hv
  rfl

theorem couponCountOf_recast (K : Fin S.coupons → Prop) [DecidablePred K] {w w' : List (Fin n)} (h : w = w')
    (t : Expr S [] w) : couponCountOf K (recast h t) = couponCountOf K t := by
  subst h
  rfl

theorem couponCountOf_recastDom (K : Fin S.coupons → Prop) [DecidablePred K] {w w' : List (Fin n)} (h : w = w')
    (c : Expr S w []) : couponCountOf K (recastDom h c) = couponCountOf K c := by
  subst h
  rfl

theorem couponCountOf_couponAt (K : Fin S.coupons → Prop) [DecidablePred K] (k : Fin S.coupons)
    {u : List (Fin n)} (h : S.input k = u) : couponCountOf K (couponAt k h) = if K k then 1 else 0 := by
  subst h
  rfl

/-- A coupon recast along an equality of its input word. -/
theorem couponCountOf_rec_input (K : Fin S.coupons → Prop) [DecidablePred K] (k : Fin S.coupons)
    {u : List (Fin n)} (h : S.input k = u) :
    couponCountOf K (h ▸ Expr.coupon k : Expr S u (S.output k)) = if K k then 1 else 0 := by
  subst h
  rfl

/-- A coupon recast along an equality of its output word. -/
theorem couponCountOf_rec_output (K : Fin S.coupons → Prop) [DecidablePred K] (k : Fin S.coupons)
    {v : List (Fin n)} (h : S.output k = v) :
    couponCountOf K (h ▸ Expr.coupon k : Expr S (S.input k) v) = if K k then 1 else 0 := by
  subst h
  rfl

theorem couponCountOf_capAt (K : Fin S.coupons → Prop) [DecidablePred K] (k : Fin S.coupons)
    (h : S.output k = []) : couponCountOf K (capAt k h) = if K k then 1 else 0 := by
  unfold capAt
  exact couponCountOf_rec_output K k h

theorem couponCountOf_readStep (K : Fin S.coupons → Prop) [DecidablePred K] {w : List (Fin n)} (q : ℕ)
    (t : Expr S [] w) : couponCountOf K (readStep q t) = couponCountOf K t := by
  unfold readStep
  split
  · rw [couponCountOf_castExpr]
    simp only [couponCountOf, couponCountOf_castExpr, Nat.add_zero]
  · rfl

theorem couponCountOf_readList (K : Fin S.coupons → Prop) [DecidablePred K] {w : List (Fin n)} :
    ∀ (qs : List ℕ) (t : Expr S [] w), couponCountOf K (readList qs t) = couponCountOf K t
  | [], _ => rfl
  | q :: qs, t => by
    rw [readList, couponCountOf_readList K qs, couponCountOf_readStep]

theorem couponCountOf_readAll (K : Fin S.coupons → Prop) [DecidablePred K] {w : List (Fin n)}
    (t : Expr S [] w) : couponCountOf K (readAll t) = couponCountOf K t :=
  couponCountOf_readList K _ t

/-- A cap system has no coupon of a set without coupons of empty output. -/
theorem couponCountOf_capSystem (K : Fin S.coupons → Prop) [DecidablePred K]
    (hK : ∀ k, K k → S.output k ≠ []) : ∀ {w : List (Fin n)} {c : Expr S w []}, IsCapSystem c →
      couponCountOf K c = 0
  | _, _, .done => rfl
  | _, _, .cap k hk rest hrest => by
    have h1 := couponCountOf_rec_output K k hk
    simp only [couponCountOf, h1, couponCountOf_capSystem K hK hrest]
    have : ¬ K k := fun h => hK k h hk
    simp [this]

end Expr

namespace Bend

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)
variable (K : Fin S.coupons → Prop) [DecidablePred K] (K' : Fin S'.coupons → Prop) [DecidablePred K']

/-- **The embedding of a signature keeps the count** of the coupons of a set along the embedding. -/
theorem couponCountOf_embedExpr (hK : ∀ k, K' (B.emb k) ↔ K k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.couponCountOf K' (embedExpr B e) = Expr.couponCountOf K e
  | _, _, .coupon k => by
    simp only [embedExpr, Expr.couponCountOf_castExpr, Expr.couponCountOf, hK k]
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [embedExpr, Expr.couponCountOf, couponCountOf_embedExpr hK f, couponCountOf_embedExpr hK g]
  | _, _, .tensor f g => by
    simp only [embedExpr, Expr.couponCountOf, couponCountOf_embedExpr hK f, couponCountOf_embedExpr hK g]

/-- **The bending of a tree state keeps the count** of the coupons of a set, when a coupon and its rotation are
counted alike. -/
theorem couponCountOf_bend (hemb : ∀ k, K' (B.emb k) ↔ K k) (hbent : ∀ k a h, K' (B.bent k a h) ↔ K k) :
    ∀ {w : List (Fin n)} (y : TreeSyn S w),
      Expr.couponCountOf K' (y.bend B).tree = Expr.couponCountOf K y.toExpr
  | _, .state k h => by
    simp only [TreeSyn.bend, bentState, TreeSyn.toExpr, Expr.couponCountOf_castExpr, Expr.couponCountOf,
      Expr.couponCountOf_rec_input, hemb k]
  | _, .grow s k h => by
    have ih := couponCountOf_bend hemb hbent s
    simp only [TreeSyn.bend, bentGrow, TreeSyn.toExpr, Expr.couponCountOf_castExpr, Expr.couponCountOf,
      Expr.couponCountOf_rec_input, hbent k, ih]
    omega
  | _, .read s => by
    have ih := couponCountOf_bend hemb hbent s
    simp only [TreeSyn.bend, bentRead, TreeSyn.toExpr, Expr.couponCountOf_castExpr, Expr.couponCountOf, ih]
  | _, .juxtapose s s' => by
    have ih := couponCountOf_bend hemb hbent s
    have ih' := couponCountOf_bend hemb hbent s'
    simp only [TreeSyn.bend, bentJuxtapose, TreeSyn.toExpr, Expr.couponCountOf_castExpr, Expr.couponCountOf,
      ih, ih']

variable {K'} in
theorem couponCountOf_closeGap (hcap : ∀ a, ¬ K' (B.capOf a)) (pre : List (Fin n)) :
    ∀ (ps post : List (Fin n)) (k : Expr S' (pre ++ post) []),
      Expr.couponCountOf K' (closeGap B pre ps post k) = Expr.couponCountOf K' k
  | [], post, k => by simp only [closeGap, Expr.couponCountOf_castExpr]
  | p :: ps, post, k => by
    simp only [closeGap, Expr.couponCountOf_castExpr, Expr.couponCountOf, Expr.couponCountOf_rec_output,
      couponCountOf_closeGap hcap pre ps post k, hcap p]
    simp

variable {K'} in
theorem couponCountOf_pairCaps (hcap : ∀ a, ¬ K' (B.capOf a)) :
    ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n)) (fin : List (Fin n))
      (rest : Expr S' (pre ++ G.map Prod.snd) []),
      Expr.couponCountOf K' (pairCaps B pre G fin rest) = Expr.couponCountOf K' rest
  | pre, [], fin, rest => by
    simp only [pairCaps, Expr.couponCountOf_castExpr, couponCountOf_closeGap B hcap]
  | pre, (ps, x) :: G, fin, rest => by
    simp only [pairCaps, Expr.couponCountOf_castExpr, couponCountOf_closeGap B hcap,
      couponCountOf_pairCaps hcap (pre ++ [x]) G fin]

/-- **The count of the bent record with readers**: that of the tree state and of the caps. -/
theorem couponCountOf_bentReadRecord (hemb : ∀ k, K' (B.emb k) ↔ K k) (hbent : ∀ k a h, K' (B.bent k a h) ↔ K k)
    (hcap : ∀ a, ¬ K' (B.capOf a)) {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    Expr.couponCountOf K' (bentReadRecord B y c) = Expr.couponCountOf K y.toExpr + Expr.couponCountOf K c := by
  simp only [bentReadRecord, bentTree, Expr.couponCountOf, Expr.couponCountOf_readAll,
    couponCountOf_bend B K K' hemb hbent, Expr.couponCountOf_castExpr, couponCountOf_pairCaps B hcap,
    couponCountOf_embedExpr B K K' hemb]

end Bend

namespace LegsX

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m} {word : Fin n → List (Fin m)}

theorem couponCountOf_readHead (K' : Fin S'.coupons → Prop) [DecidablePred K'] (L : List (Fin m)) :
    ∀ (W R : List (Fin m)), Expr.couponCountOf K' (Legs.readHead (S' := S') L W R) = 0
  | [], _ => rfl
  | b :: W, R => by simp [Legs.readHead, Expr.couponCountOf_castExpr, Expr.couponCountOf]

theorem couponCountOf_readLayer (K : Fin S.coupons → Prop) [DecidablePred K] {v w : List (Fin n)}
    {g : Expr S v w} (L : Legs.ReadLayer g) : Expr.couponCountOf K g = 0 := by
  rw [Expr.couponCountOf_heq K L.hv L.hw L.heq]
  rfl

/-- **The leg expansion keeps the count** of the coupons of a set along the expansion of the signature. -/
theorem couponCountOf_expandT (B : ExpandSig S S' word) (K : Fin S.coupons → Prop) [DecidablePred K]
    (K' : Fin S'.coupons → Prop) [DecidablePred K'] (hK : ∀ k, K' (B.emb k) ↔ K k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.couponCountOf K' (expandT B e) = Expr.couponCountOf K e
  | _, _, .coupon k => by
    simp only [expandT, Expr.couponCountOf_castExpr, Expr.couponCountOf, hK k]
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    have hf := couponCountOf_expandT B K K' hK f
    simp only [expandT]
    split
    · next L hL =>
      simp only [Expr.couponCountOf, hf, Expr.couponCountOf_castExpr, readLayerE, couponCountOf_readHead,
        couponCountOf_readLayer K L]
    · simp only [Expr.couponCountOf, hf, couponCountOf_expandT B K K' hK g]
  | _, _, .tensor f g => by
    simp only [expandT, Expr.couponCountOf_castExpr, Expr.couponCountOf, couponCountOf_expandT B K K' hK f,
      couponCountOf_expandT B K K' hK g]

end LegsX

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- A cap system of coupons of a property has no coupon of a set disjoint from it. -/
theorem couponCountOf_capsUse (P : Fin R.signature.coupons → Prop) (K : Fin R.signature.coupons → Prop)
    [DecidablePred K] (hK : ∀ k, P k → ¬ K k) :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, R.CapsUse P c → Expr.couponCountOf K c = 0
  | _, _, .done => rfl
  | _, _, .cap k hk rest hP hrest => by
    simp only [Expr.couponCountOf, Expr.couponCountOf_rec_output, couponCountOf_capsUse P K hK hrest, hK k hP]
    simp

end RecordDatum

namespace ExpansionTable

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr}
  {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- **A set of edge coupons** of the expanded diagram: it holds the edge maps and none of the unit states, counits,
nodes and field effects, and no coupon of empty output. -/
structure EdgeSet (K : Fin R.signature.coupons → Prop) : Prop where
  edge : ∀ s, K (R.sigCoupon (T.edgeMap s))
  unit : ∀ s, ¬ K (R.sigCoupon (T.unitState s))
  counit : ∀ s k, ¬ K (R.sigCoupon (T.counit s k))
  node : ∀ s a b, ¬ K (R.sigCoupon (T.node s a b))
  field : ∀ s i, ¬ K (R.sigCoupon (T.fieldEffect s i))
  out_ne : ∀ k, K k → R.signature.output k ≠ []

variable {K : Fin R.signature.coupons → Prop} [DecidablePred K]

theorem couponCountOf_growAt (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    Expr.couponCountOf K (T.growAt B p ℓ k hin v hout).2 =
      Expr.couponCountOf K B.2 + if B.1[p]? = some ℓ then (if K (R.sigCoupon k) then 1 else 0) else 0 := by
  unfold growAt
  by_cases h : B.1[p]? = some ℓ
  · rw [dite_of_pos h, ite_of_pos h]
    simp only [Expr.couponCountOf_recast, Expr.couponCountOf, Expr.couponCountOf_couponAt]
    omega
  · rw [dite_of_neg h, ite_of_neg h, Nat.add_zero]

variable {T}

theorem couponCountOf_nodeAt (hK : T.EdgeSet K) (B : T.Build) (p : ℕ) (s : Bool) :
    Expr.couponCountOf K (T.nodeAt B p s).2 = Expr.couponCountOf K B.2 := by
  unfold nodeAt
  refine (couponCountOf_growAt (K := K) T B p _ _ _ _ _).trans ?_
  simp [hK.node]

theorem couponCountOf_fieldNodeAt (hK : T.EdgeSet K) (B : T.Build) (p : ℕ) (s : Bool)
    (j : Fin (shoreFields Pr s).length) :
    Expr.couponCountOf K (T.fieldNodeAt B p s j).2 = Expr.couponCountOf K B.2 := by
  unfold fieldNodeAt
  refine (couponCountOf_growAt (K := K) T B p _ _ _ _ _).trans ?_
  simp [hK.node]

theorem couponCountOf_fieldAt (hK : T.EdgeSet K) (B : T.Build) (p : ℕ) (s : Bool)
    (j : Fin (shoreFields Pr s).length) :
    Expr.couponCountOf K (T.fieldAt B p s j).2 = Expr.couponCountOf K B.2 := by
  unfold fieldAt
  refine (couponCountOf_growAt (K := K) T B p _ _ _ _ _).trans ?_
  simp [hK.field]

theorem couponCountOf_fieldsAt (hK : T.EdgeSet K) (p : ℕ) (s : Bool) :
    ∀ (B : T.Build) (js : List (Fin (shoreFields Pr s).length)),
      Expr.couponCountOf K (T.fieldsAt p s B js).2 = Expr.couponCountOf K B.2
  | B, [] => rfl
  | B, j :: js => by
    rw [fieldsAt, couponCountOf_fieldsAt hK p s _ js, couponCountOf_fieldAt hK, couponCountOf_fieldNodeAt hK]

theorem couponCountOf_counitAt (hK : T.EdgeSet K) (B : T.Build) (p : ℕ) (s : Bool) :
    Expr.couponCountOf K (T.counitAt B p s).2 = Expr.couponCountOf K B.2 := by
  unfold counitAt
  by_cases h : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt B.1 p) = chargeAt B.1 p
  · rw [dif_pos h]
    refine (couponCountOf_growAt (K := K) T B p _ _ _ _ _).trans ?_
    simp [hK.counit]
  · rw [dif_neg h]

theorem couponCountOf_edgeAt (hK : T.EdgeSet K) (B : T.Build) (p : ℕ) (s : Bool) :
    Expr.couponCountOf K (T.edgeAt B p s).2 =
      Expr.couponCountOf K B.2 + if B.1[p]? = some (s, Degree.negOne) then 1 else 0 := by
  unfold edgeAt
  refine (couponCountOf_growAt (K := K) T B p _ _ _ _ _).trans ?_
  simp [hK.edge]

theorem couponCountOf_rootState (hK : T.EdgeSet K) (s : Bool) :
    Expr.couponCountOf K (T.rootState s).2 = 0 := by
  unfold rootState
  simp only [Expr.couponCountOf_recast]
  rw [Expr.couponCountOf_rec_input]
  simp [hK.unit]

/-- **The edge maps of the off-tree legs**: one edge coupon for every leg of the left shore. -/
theorem couponCountOf_edgesUpTo (hK : T.EdgeSet K) (B : T.Build) : ∀ p : ℕ,
    Expr.couponCountOf K (T.edgesUpTo B p).2 =
      Expr.couponCountOf K B.2 + (B.1.take p).countP (fun ℓ => ℓ = legLabel N false)
  | 0 => by simp [edgesUpTo_zero]
  | p + 1 => by
    rw [edgesUpTo_succ, edgeStep]
    refine (couponCountOf_growAt (K := K) T _ p _ _ _ _ _).trans ?_
    rw [couponCountOf_edgesUpTo hK B p]
    have hfst : (T.edgesUpTo B p).1[p]? = B.1[p]? := by
      rw [T.edgesUpTo_fst, List.getElem?_mapIdx]
      cases B.1[p]? <;> simp
    rw [hfst]
    by_cases hp : p < B.1.length
    · rw [List.take_succ, List.getElem?_eq_getElem hp, List.countP_append]
      by_cases hb : B.1[p] = legLabel N false
      · simp [hb, hK.edge]
        omega
      · simp [hb]
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
      simp

theorem couponCountOf_closedTree (hK : T.EdgeSet K) (B : T.Build) :
    Expr.couponCountOf K (T.closedTree B) =
      Expr.couponCountOf K B.2 + B.1.countP (fun ℓ => ℓ = legLabel N false) := by
  unfold closedTree
  rw [Expr.couponCountOf_recast, edgeAll, couponCountOf_edgesUpTo hK, List.take_length]

variable [NeZero q] (x : FieldedInput Pr)

omit [NeZero q] in
theorem countP_flatMap_one {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), (∀ e ∈ l, (f e).countP p = 1) → (l.flatMap f).countP p = l.length
  | [], _ => rfl
  | e :: l, h => by
    rw [List.flatMap_cons, List.countP_append, h e (by simp),
      countP_flatMap_one p f l (fun e' he' => h e' (by simp [he'])), List.length_cons]
    omega

/-- **One step of the walk** adds one edge coupon for a step down and none otherwise. -/
theorem couponCountOf_buildStep (hK : T.EdgeSet K) (st st₁ : WalkState) (B : T.Build) (step : WalkStep)
    (h : walkStep x.graph.val st step = some st₁) (hinv : T.WalkInv x st B) :
    Expr.couponCountOf K (T.buildStep x st B step).2 + st.downs.length =
      Expr.couponCountOf K B.2 + st₁.downs.length := by
  obtain ⟨tag, e⟩ := step
  rcases hs : st.stack with _ | ⟨v, tail⟩
  · simp [walkStep, hs] at h
  rcases tag with _ | _ | _ | tag
  · simp only [walkStep, hs] at h
    obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [T.buildStep_down x hs hf, couponCountOf_fieldsAt hK, couponCountOf_edgeAt hK, couponCountOf_nodeAt hK]
    have hB1 := hinv.1.trans (walkLabels_cons x st v tail hs)
    obtain ⟨-, f3⟩ := T.nodeAt_mid B _ _ v.1 _ hB1
    rw [length_legLabels] at f3
    have hp : (T.nodeAt B st.legs.length v.1).1[st.legs.length]? = some (v.1, Degree.negOne) := by
      rw [f3]
      have := (take_append_cons (st.legs.map fun y => legLabel N y.2.1)
        ((v.1, Degree.canon (carrierCharge Res N x st v + 1)) ::
          tail.map fun u => (u.1, Degree.canon (carrierCharge Res N x st u))) (v.1, Degree.negOne)).2.2
      rw [length_legLabels] at this
      exact this
    rw [if_pos hp]
    simp only [List.length_append, List.length_singleton]
    omega
  · rcases tail with _ | ⟨u, rest⟩
    · simp [walkStep, hs] at h
    simp only [walkStep, hs, Option.some.injEq] at h
    subst h
    rw [T.buildStep_up x hs, couponCountOf_counitAt hK]
  · simp only [walkStep, hs] at h
    obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [T.buildStep_leg x hs, couponCountOf_nodeAt hK]
  · simp [walkStep, hs] at h

/-- **The walk** adds one edge coupon for each step down. -/
theorem couponCountOf_buildWalk {root : L.K} (TL : T.Laws root) (hK : T.EdgeSet K) (st' : WalkState)
    (close : ∀ v ∈ st'.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st' v) :
    ∀ (walk : List WalkStep) (st : WalkState) (B : T.Build),
    walkRun x.graph.val st walk = some st' → st'.entered.Nodup → WalkGood x st →
      T.WalkInv x st B →
        Expr.couponCountOf K (T.buildWalk x st B walk).2 + st.downs.length =
          Expr.couponCountOf K B.2 + st'.downs.length
  | [], st, B, h, _, _, _ => by
    cases h
    rfl
  | step :: rest, st, B, h, hnd, hgood, hinv => by
    simp only [walkRun] at h
    cases hs : walkStep x.graph.val st step with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      obtain ⟨i₁, g₁⟩ := T.walkInv_step_run TL x st' close step rest st st₁ B hs h hnd hgood hinv
      have e1 := couponCountOf_buildStep x hK st st₁ B step hs hinv
      have e2 := couponCountOf_buildWalk TL hK st' close rest st₁ _ h hnd g₁ i₁
      have hb : T.buildWalk x st B (step :: rest) = T.buildWalk x st₁ (T.buildStep x st B step) rest := by
        simp only [buildWalk]
        rw [hs]
      rw [hb]
      omega

/-- **The edge coupons of the expanded diagram**, for a correct plane tree code of an input legal for the residue
palette: the cap system closes the word, and the closed tree has one edge coupon for every edge (Lemma 15.7: each
edge is replaced by one `U`). -/
theorem couponCountOf_closedTree_treeState {root : L.K} (TL : T.Laws root) (hK : T.EdgeSet K) (hlaw : Res.Law x)
    (code : PlaneTreeCode) (hc : PlaneTreeCorrect x.graph.val code) :
    (T.capSysOf x code).isSome ∧
      Expr.couponCountOf K (T.closedTree (T.treeState x code)) = x.graph.val.edges.length := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hc.replays
  have hnd : st.entered.Nodup := (hc.entered st hst).nodup_iff.mpr (nodup_vertexCodes x)
  obtain ⟨i0, g0⟩ := T.walkInv_init TL x code.1
  have hval : ∀ e ∈ st.downs, e < x.graph.val.edges.length :=
    walkRun_downs_lt x code.2.1 _ st hst (by simp [WalkState.init])
  have hdnd := hc.downs_nodup st hst
  have hlegs := hc.legs st hst
  have close : ∀ v ∈ st.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v :=
    fun v hv => closable_of_law x hlaw st hlegs hdnd hval v ((hc.entered st hst).subset hv)
  obtain ⟨i1, g1⟩ := T.walkInv_buildWalk TL x st close code.2.1 (WalkState.init code.1) _ hst hnd g0 i0
  have hcount := couponCountOf_buildWalk x TL hK st close code.2.1 (WalkState.init code.1) _ hst hnd g0 i0
  rw [couponCountOf_fieldsAt hK, couponCountOf_rootState hK] at hcount
  have hstack : st.stack = [code.1] := hc.returns st hst
  have hrootE : code.1 ∈ st.entered := g1.word_mem code.1 (by simp [walkWord, hstack])
  have i2 := T.walkInv_up TL x st _ code.1 [] hstack (close code.1 hrootE) i1
  have htree : T.treeState x code = T.counitAt (T.buildWalk x (WalkState.init code.1)
      (T.fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1)) code.2.1)
      st.legs.length code.1.1 := by
    simp only [treeState, hst, Option.getD_some]
  have i2' : T.WalkInv x { st with stack := [] } (T.treeState x code) := by
    rw [htree]; exact i2
  have h1 : (T.treeState x code).1 = st.legs.map fun y => legLabel N y.2.1 := by
    rw [i2'.1]
    simp [walkLabels]
  have hcap : CapWord x st.legs
      ((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs) :=
    ⟨hlegs, List.nodup_range.filter _⟩
  have hsome := T.capSys_isSome x code.2.2 st.legs _ hcap (hc.caps st hst)
  rw [← h1] at hsome
  refine ⟨by simpa [capSysOf, hst] using hsome, ?_⟩
  rw [couponCountOf_closedTree hK, htree, couponCountOf_counitAt hK, ← htree, h1]
  have hinit : (WalkState.init code.1).downs.length = 0 := rfl
  -- the legs of the left shore: one for each off-tree edge
  set offs := (List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs with hoffs
  have hone : ∀ e ∈ offs, (edgeLegs x.graph.val e).countP
      (fun y : ℕ × VertexCode => decide (legLabel N y.2.1 = legLabel N false)) = 1 := by
    intro e he
    have hlt : e < x.graph.val.edges.length := by
      simpa [hoffs] using (List.mem_filter.mp he).1
    unfold edgeLegs
    rw [List.getElem?_eq_getElem hlt]
    simp [legLabel]
  have hleft : (st.legs.map fun y => legLabel N y.2.1).countP (fun ℓ => ℓ = legLabel N false) = offs.length := by
    rw [List.countP_map, hlegs.countP_eq]
    exact countP_flatMap_one _ _ _ hone
  have hperm := (offs_downs_perm x st.downs hdnd hval).length_eq
  simp only [List.length_append, List.length_range] at hperm
  rw [← hoffs] at hperm
  omega

end ExpansionTable

/-- **The coupons at the numbers of the edge maps and of their rotations**: the number of an edge map `e s` or
`e s + C`, in any signature. -/
def edgeIdx {m : ℕ} (e : Bool → ℕ) (C : ℕ) (j : Fin m) : Prop := ∃ s, j.val = e s ∨ j.val = e s + C

instance {m : ℕ} (e : Bool → ℕ) (C : ℕ) : DecidablePred (edgeIdx (m := m) e C) := fun j => by
  unfold edgeIdx; infer_instance

namespace ExpansionTable

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr}
  {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- The edge maps of the expanded diagram as coupons of its signature. -/
def baseEdge (k : Fin R.signature.coupons) : Prop := ∃ s, k.val = (T.edgeMap s).val

instance : DecidablePred T.baseEdge := fun k => by unfold baseEdge; infer_instance

/-- The numbers of the edge maps. -/
def edgeNum (s : Bool) : ℕ := (T.edgeMap s).val

theorem baseEdge_edgeSet : T.EdgeSet T.baseEdge := by
  have key : ∀ (k : Fin R.coupons) (s : Bool), (R.sigCoupon k).val = (T.edgeMap s).val → k = T.edgeMap s :=
    fun k s h => Fin.ext h
  refine ⟨fun s => ⟨s, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨s', h⟩
    have h1 := T.unitState_in s
    rw [key _ _ h, T.edgeMap_in] at h1
    simp at h1
  · rintro s k ⟨s', h⟩
    have h1 := T.counit_out s k
    rw [key _ _ h, T.edgeMap_out] at h1
    simp at h1
  · rintro s a b ⟨s', h⟩
    have h1 := T.node_out s a b
    rw [key _ _ h, T.edgeMap_out] at h1
    simp at h1
  · rintro s i ⟨s', h⟩
    have h1 := T.fieldEffect_out s i
    rw [key _ _ h, T.edgeMap_out] at h1
    simp at h1
  · rintro k ⟨s, h⟩ hk
    have hk' : k = R.sigCoupon (T.edgeMap s) := Fin.ext h
    rw [hk', R.sigCoupon_output, T.edgeMap_out] at hk
    simp at hk

variable (hdual : ∀ a, R.dual (R.dual a) = a)

theorem edgeIdx_bendEmb (k : Fin R.signature.coupons) :
    edgeIdx T.edgeNum R.coupons ((R.bendSignature hdual).emb k) ↔ T.baseEdge k := by
  have he : ∀ s, T.edgeNum s < R.coupons := fun s => (T.edgeMap s).isLt
  show edgeIdx T.edgeNum R.coupons (R.bendEmb hdual k) ↔ _
  unfold edgeIdx baseEdge
  unfold edgeNum at he ⊢
  by_cases h : k.val < R.coupons
  · rw [R.bendEmb_coupon hdual h]
    simp only
    constructor
    · rintro ⟨s, hs | hs⟩
      · exact ⟨s, hs⟩
      · have := he s; omega
    · rintro ⟨s, hs⟩; exact ⟨s, Or.inl hs⟩
  · rw [R.bendEmb_cupCap hdual h]
    simp only
    constructor
    · rintro ⟨s, hs | hs⟩ <;> (have := he s; omega)
    · rintro ⟨s, hs⟩; have := he s; omega

theorem edgeIdx_bendRot (k : Fin R.signature.coupons) (a : Fin R.letters) (h : R.signature.input k = [a]) :
    edgeIdx T.edgeNum R.coupons ((R.bendSignature hdual).bent k a h) ↔ T.baseEdge k := by
  have he : ∀ s, T.edgeNum s < R.coupons := fun s => (T.edgeMap s).isLt
  have hk := R.bendRot_lt h
  show edgeIdx T.edgeNum R.coupons (R.bendRot hdual k a h) ↔ _
  unfold edgeIdx baseEdge
  simp only [RecordDatum.bendRot]
  constructor
  · rintro ⟨s, hs | hs⟩
    · have := he s; unfold edgeNum at this hs; omega
    · exact ⟨s, by unfold ExpansionTable.edgeNum at hs; omega⟩
  · rintro ⟨s, hs⟩; exact ⟨s, Or.inr (by unfold edgeNum; omega)⟩

theorem not_edgeIdx_bendCap (a : Fin R.letters) :
    ¬ edgeIdx T.edgeNum R.coupons ((R.bendSignature hdual).capOf a) := by
  have he : ∀ s, T.edgeNum s < R.coupons := fun s => (T.edgeMap s).isLt
  show ¬ edgeIdx T.edgeNum R.coupons (R.bendCap hdual (R.dual a))
  unfold edgeIdx
  simp only [RecordDatum.bendCap]
  rintro ⟨s, hs | hs⟩ <;> (have := he s; omega)

variable [NeZero q] (x : FieldedInput Pr)

/-- **The edge coupons of the bent compiled expression with readers** (Lemma 15.7, Lemma 15.18): it is a read tree
state with one edge coupon (an edge map or its rotation) for every edge, followed by caps without edge coupons. -/
theorem bentReadCompiledExpr_edges {root : L.K} (TL : T.Laws root) (hlaw : Res.Law x) (code : PlaneTreeCode)
    (hc : PlaneTreeCorrect x.graph.val code) :
    ∃ (w : List (Fin R.letters)) (A : Expr (R.bendDatum hdual).signature [] w)
      (c : Expr (R.bendDatum hdual).signature w []),
      T.bentReadCompiledExpr x hdual code = Expr.comp A c ∧
        Expr.couponCountOf (edgeIdx T.edgeNum R.coupons) A = x.graph.val.edges.length ∧
        Expr.couponCountOf (edgeIdx T.edgeNum R.coupons) c = 0 := by
  obtain ⟨hsome, hcount⟩ := couponCountOf_closedTree_treeState x TL T.baseEdge_edgeSet hlaw code hc
  obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨_, readAll (Bend.bentTree (R.bendSignature hdual) (T.closedSyn x code)),
    Bend.bentCaps (R.bendSignature hdual) (T.closedSyn x code) c, ?_, ?_, ?_⟩
  · unfold bentReadCompiledExpr
    rw [hcs]
    rfl
  · refine (Expr.couponCountOf_readAll _ _).trans ?_
    refine (Bend.couponCountOf_bend (R.bendSignature hdual) T.baseEdge _ (T.edgeIdx_bendEmb hdual)
        (T.edgeIdx_bendRot hdual) _).trans ?_
    rw [T.closedSyn_toExpr]
    exact hcount
  · refine (Expr.couponCountOf_castExpr _ _ _ _).trans ?_
    refine (Bend.couponCountOf_pairCaps (R.bendSignature hdual) (T.not_edgeIdx_bendCap hdual) _ _ _ _).trans ?_
    refine (Expr.couponCountOf_castExpr _ _ _ _).trans ?_
    refine (Bend.couponCountOf_embedExpr (R.bendSignature hdual) T.baseEdge _ (T.edgeIdx_bendEmb hdual) _).trans ?_
    exact Expr.couponCountOf_capSystem _ T.baseEdge_edgeSet.out_ne (T.isCapSystem_capSys _ _ c hcs)

end ExpansionTable

namespace LegsX

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (M : R.LegMapTo R')
  (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a))

/-- **The cap replacement keeps the count** of a set of coupons kept by the leg map and disjoint from the letter
caps: the tree state is expanded coupon by coupon, its caps become letter caps. -/
theorem couponCountOf_capReplacedRecord (K : Fin R.signature.coupons → Prop) [DecidablePred K]
    (K' : Fin R'.signature.coupons → Prop) [DecidablePred K'] (hK : ∀ k, K' (M.sig.emb k) ↔ K k)
    (hcap : ∀ k, R'.IsLetterCap k → ¬ K' k) {w : List (Fin R.letters)} (A : Expr R.signature [] w)
    (c : Expr R.signature w []) (hc : Expr.couponCountOf K c = 0) :
    Expr.couponCountOf K' (capReplacedRecord M hword (Expr.comp A c)) = Expr.couponCountOf K A := by
  rw [capReplacedRecord_comp, Expr.couponCountOf]
  erw [Expr.couponCountOf_readAll, couponCountOf_expandT M.sig K K' hK]
  have : Expr.couponCountOf K' (capRepl M hword c) = 0 := by
    by_cases h : ∃ c', CapReplace M hword c c'
    · exact RecordDatum.couponCountOf_capsUse R'.IsLetterCap K' hcap (RecordDatum.capsUse_of_capsWith
        (capsWith_capReplace M hword (capReplace_capRepl M hword h)))
    · have e : capRepl M hword c = expandT M.sig c := dif_neg h
      exact (congrArg (Expr.couponCountOf K') e).trans ((couponCountOf_expandT M.sig K K' hK c).trans hc)
  rw [this, Nat.add_zero]

end LegsX

namespace ResolvedChargedData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ j, Fin (rs j).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
  (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws)

/-- **The edge coupons of the compilation at the fused datum** (Lemma 15.7, Lemma 15.18): the coupons at the numbers
of the edge maps of the expanded diagram and of their rotations, each the image of one edge coupon `U`. -/
def RNatEdgeCoupon : Fin (X.fusedInputsSys srt rs reader hR).datum.signature.coupons → Prop :=
  edgeIdx X.scalarTable.edgeNum X.base.coupons

instance decRNatEdgeCoupon : DecidablePred (X.RNatEdgeCoupon srt rs reader hR) := fun j => by
  unfold RNatEdgeCoupon; infer_instance

/-- **The number of edge coupons of the compilation at the fused datum is the number of edges** (Lemma 15.7: each
edge is replaced by one `U`; Lemma 15.18): at every context, the expression of `X.rnatCompilationSys` has exactly
`|E|` coupons at the numbers of the edge maps and their rotations. -/
theorem rnatCompilationSys_edgeCount (x : OddContext D period X.ι) :
    Expr.couponCountOf (X.RNatEdgeCoupon srt rs reader hR) ((X.rnatCompilationSys srt rs reader hR).expr x) =
      edgeCount x := by
  have := neZero_of_oddContext x
  obtain ⟨w, A, c, he, hA, hc⟩ := X.scalarTable.bentReadCompiledExpr_edges X.scalarBase_dual_dual
    x.val.val.val.val X.scalarTable_laws x.val.val.val.property
    ((Classical.choice (Geometry.nonempty_planeTreeProgram_odd X.ι Geometry.mapContourProgram)).program.run x)
    ((Classical.choice (Geometry.nonempty_planeTreeProgram_odd X.ι Geometry.mapContourProgram)).correct x)
  have hexpr : (X.rnatCompilationSys srt rs reader hR).expr x =
      LegsX.capReplacedRecord (X.fusedLegMapSys srt rs reader) (X.fusedLegMap_word_dualSys srt rs reader)
        (Expr.comp A c) :=
    (rfl : (X.rnatCompilationSys srt rs reader hR).expr x = LegsX.capReplacedRecord (X.fusedLegMapSys srt rs reader)
        (X.fusedLegMap_word_dualSys srt rs reader) (X.scalarTable.bentReadCompiledExpr x.val.val.val.val
          X.scalarBase_dual_dual
          ((Classical.choice (Geometry.nonempty_planeTreeProgram_odd X.ι Geometry.mapContourProgram)).program.run x))).trans
      (congrArg (LegsX.capReplacedRecord (X.fusedLegMapSys srt rs reader) (X.fusedLegMap_word_dualSys srt rs reader)) he)
  have hlt : ∀ s, X.scalarTable.edgeNum s < X.base.coupons := fun s => (X.scalarTable.edgeMap s).isLt
  have hK : ∀ j, edgeIdx (m := ((X.fusedSys srt rs reader).bendDatum
        (X.fused_dual_dualSys srt rs reader)).signature.coupons) X.scalarTable.edgeNum X.base.coupons
        ((X.fusedLegMapSys srt rs reader).sig.emb j) ↔
      edgeIdx (m := (X.base.bendDatum X.base_dual_dual).signature.coupons) X.scalarTable.edgeNum X.base.coupons j :=
    fun j => by
      unfold edgeIdx
      rw [(X.fusedLegMapSys srt rs reader).emb_val j]
  have hcap : ∀ j, ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).IsLetterCap j →
      ¬ edgeIdx X.scalarTable.edgeNum X.base.coupons j := by
    rintro j hj ⟨s, hs⟩
    have hb : X.scalarTable.edgeNum s + X.base.coupons <
        (X.base.bendDatum X.base_dual_dual).signature.coupons := by
      show _ < X.base.coupons + X.base.coupons + _ + _
      have := hlt s
      omega
    have h1 := (X.pairGroupingSys srt rs reader).fusedIdx_lt ⟨_, hb⟩
    have h2 : (⟨_, hb⟩ : Fin (X.base.bendDatum X.base_dual_dual).signature.coupons).val =
      X.scalarTable.edgeNum s + X.base.coupons := rfl
    unfold RecordDatum.IsLetterCap at hj
    change X.scalarTable.edgeNum s + X.base.coupons <
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).coupons at h1
    rcases hs with hs | hs <;> omega
  unfold RNatEdgeCoupon
  rw [hexpr]
  exact (LegsX.couponCountOf_capReplacedRecord _ _ _ _ hK hcap A c hc).trans hA

/-- **The edge coupons of the compilation are the weighted matrix** (Lemma 15.7, Lemma 15.18): the edge maps of the
expanded diagram have the entries `invRoot · H(x, y)` of the block of the weighted matrix, and every edge coupon of the
fused datum is the image under the leg map of an edge map or of its rotation, its matrix being that coupon read on the
expanded words. With `invRoot = 1` the edge coupons carry `C` itself, and scaling them by `r⁻¹` gives `C/r`. -/
def RNatEdgeMatrices : Prop :=
  (∀ s y x, X.scalarBase.couponMatrix (X.scalarTable.edgeMap s) (X.scalarTable.edgeMap_in s)
      (X.scalarTable.edgeMap_out s) (y, ()) (x, ()) =
    X.scalarTable.invRoot * blockAt (recordPresentation D X.ι) s (X.scalarTable.colour s Degree.negOne x)
      (X.scalarTable.colour (!s) Degree.one y)) ∧
  ∀ j, X.RNatEdgeCoupon srt rs reader hR j →
    ∃ (s : Bool) (k : Fin (X.base.bendDatum X.base_dual_dual).signature.coupons),
      (X.fusedLegMapSys srt rs reader).sig.emb k = j ∧
      (HEq ((X.base.bendDatum X.base_dual_dual).signatureMat k) (X.base.coupon (X.scalarTable.edgeMap s)) ∨
        HEq ((X.base.bendDatum X.base_dual_dual).signatureMat k)
          (X.base.bentMatrix X.base_dual_dual (X.scalarTable.edgeMap s))) ∧
      ∀ y x, ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signatureMat
          ((X.fusedLegMapSys srt rs reader).sig.emb k) y x =
        (LegsX.wordIso _ _ (X.fusedLegMapSys srt rs reader).word (X.fusedLegMapSys srt rs reader).iso
            ((X.base.bendDatum X.base_dual_dual).signature.output k) *
          (X.base.bendDatum X.base_dual_dual).signatureMat k *
          (LegsX.wordIso _ _ (X.fusedLegMapSys srt rs reader).word (X.fusedLegMapSys srt rs reader).iso
            ((X.base.bendDatum X.base_dual_dual).signature.input k))ᵀ.map (X.base.bendDatum X.base_dual_dual).conj)
          (cast (congrArg (WordIdx _) ((X.fusedLegMapSys srt rs reader).sig.emb_output k)) y)
          (cast (congrArg (WordIdx _) ((X.fusedLegMapSys srt rs reader).sig.emb_input k)) x)

/-- **The edge coupons of the compilation are the weighted matrix.** -/
theorem rnatEdgeMatrices : X.RNatEdgeMatrices srt rs reader hR := by
  refine ⟨fun s y x => X.scalarTable_laws.edgeMap s y x, ?_⟩
  rintro j ⟨s, hs⟩
  have hlt : X.scalarTable.edgeNum s < X.base.coupons := (X.scalarTable.edgeMap s).isLt
  have e1 : X.scalarBase.coupons = X.base.coupons := rfl
  have e2 : X.complexData.coupons = X.base.coupons := rfl
  have hsig : (X.base.bendDatum X.base_dual_dual).signature.coupons =
      X.base.coupons + X.base.coupons + X.base.letters + X.base.letters := rfl
  have hj : j.val < (X.base.bendDatum X.base_dual_dual).signature.coupons := by
    rw [hsig]; rcases hs with hs | hs <;> omega
  refine ⟨s, ⟨j.val, hj⟩, Fin.ext ((X.fusedLegMapSys srt rs reader).emb_val _), ?_,
    (X.fusedLegMapSys srt rs reader).coupon_eq _⟩
  have hjc : j.val < X.base.coupons + X.base.coupons := by rcases hs with hs | hs <;> omega
  have h1 := (X.base.bendDatum X.base_dual_dual).signatureMat_heq_coupon ⟨j.val, hj⟩ hjc
  have h2 := X.base.bendDatum_coupon_heq_lt X.base_dual_dual ⟨j.val, hjc⟩
  have e3 : X.scalarTable.edgeNum s = (X.table.edgeMap s).val := rfl
  rcases hs with hs | hs
  · left
    have hjv : j.val < X.base.coupons := by omega
    have e : (⟨j.val, hjv⟩ : Fin X.base.coupons) = X.scalarTable.edgeMap s := Fin.ext (by
      show j.val = X.scalarTable.edgeNum s; exact hs)
    exact h1.trans ((h2 hjv).trans (by rw [e]))
  · right
    have hjv : ¬ j.val < X.base.coupons := by omega
    have h3 := X.base.bendDatum_coupon_heq_ge X.base_dual_dual ⟨j.val, hjc⟩ hjv
    have e : (⟨j.val - X.base.coupons, by omega⟩ : Fin X.base.coupons) = X.scalarTable.edgeMap s :=
      Fin.ext (by show j.val - X.base.coupons = X.scalarTable.edgeNum s; omega)
    exact h1.trans (h3.trans (by rw [e]))

/-- With the root `1`, the edge maps have the inverse root `1`: they carry the weighted matrix itself. -/
theorem scalarTable_invRoot_eq_one (h : X.root = 1) : X.scalarTable.invRoot = 1 := by
  have := X.scalarTable_laws.invRoot_mul
  rwa [h, mul_one] at this

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
