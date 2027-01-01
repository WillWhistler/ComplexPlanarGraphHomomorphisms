module

public import SymPlGH.Even.Direct.Route.RouteOccReadText
public import SymPlGH.Even.Direct.ShapeIslandCores

/-!
# The decoders of the owner recipes lie inside their island cores

Lemma 14.37 (the decoders sit inside the island cores), Lemmas 14.22 and 14.23.

The vacua and the old labels of the table are no decoders (`ReplayTable.vacua_not_decoders`,
`ReplayTable.old_not_decoders`). Every owner recipe with a shape of the route has its coupons outside its islands at
labels of no decoder (`RouteRecipeShape.decOutR`): the completed owners have no decoder; the owner of a retired island
is its vacuum, no decoder, followed by its enlarged recipe, an island; the ungluing writes an old coupon, the current
cup; and the fusion keeps the maps of the owners of its disk and writes coupon nodes of the disk that are no decoders,
vacua, transports and adjoint products, none a decoder (`ReplayTable.FoldedExtraction.fusedOwner_decOutR`). A
respelled recipe has its coupons outside its islands at labels of no decoder when the recipe has
(`decOutR_of_respellRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The labels of the table that are no decoders -/

section Table

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end Table

/-! ## The pieces -/

section Pieces

variable {n : ℕ} {S : CouponSignature n} {closeL : ℕ → Bool} {NT : NodeTables S}

/-- A composite of recipes with decoders inside their cores has its decoders inside its cores. -/
theorem decOutR_comp_of {f g : Recipe} (hf : DecOutR closeL NT f) (hg : DecOutR closeL NT g) :
    DecOutR closeL NT (.comp f g) :=
  Or.inr ⟨hf, hg⟩

/-- A composite failing the island test has its decoders inside its islands only when both arms have. -/
theorem DecOutR.arms {f g : Recipe} (h : DecOutR closeL NT (.comp f g)) (hi : isIslandR closeL (.comp f g) = false) :
    DecOutR closeL NT f ∧ DecOutR closeL NT g :=
  h.resolve_left fun h' => absurd (hi.symm.trans h') Bool.false_ne_true

/-- Identity expressions have no decoders outside the cores. -/
theorem decOutR_idsE (e₀ : ℕ) : ∀ as : List ℕ, DecOutR closeL NT (idsE e₀ as)
  | [] => trivial
  | _ :: as => ⟨trivial, decOutR_idsE e₀ as⟩

/-- A bend has no decoders outside the cores when its body has none. -/
theorem decOutR_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : Recipe} (hβ : DecOutR closeL NT β) :
    DecOutR closeL NT (bendE e₀ s₁ is os β) :=
  decOutR_comp_of ⟨decOutR_idsE e₀ is, hβ⟩ ⟨trivial, decOutR_idsE e₀ os⟩

/-- An input bend has no decoders outside the cores when its body has none. -/
theorem decOutR_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : Recipe} (hg : DecOutR closeL NT g) :
    DecOutR closeL NT (bendInE e₀ c d us g) :=
  decOutR_comp_of ⟨decOutR_idsE e₀ us, trivial⟩ ⟨hg, trivial⟩

/-- An output bend has no decoders outside the cores when its body has none. -/
theorem decOutR_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : Recipe} (hf : DecOutR closeL NT f) :
    DecOutR closeL NT (bendOutE e₀ c d vs f) :=
  decOutR_comp_of ⟨trivial, hf⟩ ⟨trivial, decOutR_idsE e₀ vs⟩

/-- Rotating past has no decoders outside the cores when its parts have none. -/
theorem decOutR_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Recipe} (hT : DecOutR closeL NT T)
    (hJ : DecOutR closeL NT J) : DecOutR closeL NT (rotPastE e₀ a a' us rs T J) :=
  decOutR_comp_of (decOutR_comp_of (decOutR_comp_of ⟨decOutR_idsE e₀ us, trivial⟩ ⟨hT, trivial⟩)
    ⟨trivial, hJ, trivial⟩) ⟨trivial, decOutR_idsE e₀ rs, trivial⟩

/-- Capping has no decoders outside the cores when its body has none. -/
theorem decOutR_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : Recipe} (hJ : DecOutR closeL NT J) :
    DecOutR closeL NT (capAtE e₀ a' ls rs J) :=
  decOutR_comp_of hJ ⟨decOutR_idsE e₀ ls, trivial, decOutR_idsE e₀ rs⟩

/-- **The bent transport has no decoder outside its islands** when the transport label is no decoder. -/
theorem decOutR_tauE {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (htr : NT.decoder T.transportLabel = false)
    {e₀ x a b c m c' m' : ℕ} : DecOutR closeL NT (T.tauE e₀ x a b c m c' m') :=
  decOutR_bendOutE (decOutR_bendInE htr)

/-- **The splitting of a current has no decoder outside its islands** when its adjoint product is no decoder. -/
theorem decOutR_currentSplitE {e₀ c s₁ pw l r lab : ℕ} (h : NT.decoder lab = false) :
    DecOutR closeL NT (ReplayTable.currentSplitE e₀ c s₁ pw l r lab) :=
  decOutR_bendE h

end Pieces

/-! ## The fusion -/

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {n : ℕ} {S : CouponSignature n} {closeL : ℕ → Bool} {NT : NodeTables S}

/-- The optional identity has no decoders outside the cores. -/
theorem decOutR_idOpt (o : Option ℕ) : DecOutR closeL NT (X.idOpt F o) := by
  cases o <;> trivial

/-- The optional vacuum expression has no decoders outside the cores when its vacuum is not a
decoder. -/
theorem decOutR_vexprE {o : Option ℕ} (h : ∀ ω, o = some ω → NT.decoder ω = false) :
    DecOutR closeL NT (X.vexprE F o) := by
  cases o with
  | none => trivial
  | some ω => exact h ω rfl

/-- The optional transition has no decoders outside the cores. -/
theorem decOutR_tauOpt (htr : NT.decoder T.transportLabel = false) (x : ℕ) (o : Option ℕ) :
    DecOutR closeL NT (X.tauOpt F ws x o) := by
  cases o with
  | none => trivial
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      trivial
    · rw [X.tauOpt_of_ne hE]
      exact decOutR_tauE T htr

/-- The pair transition has no decoders outside the cores. -/
theorem decOutR_pairTransE (htr : NT.decoder T.transportLabel = false) (x : ℕ) (fb fa : Option ℕ) :
    DecOutR closeL NT (X.pairTransE F ws x fb fa) :=
  decOutR_comp_of ⟨X.decOutR_idOpt _, X.decOutR_tauOpt htr x _⟩ ⟨X.decOutR_tauOpt htr x _, X.decOutR_idOpt _⟩

/-- Joining a vacuum has no decoders outside the cores. -/
theorem decOutR_vjoinE (hpa : ∀ L R, NT.decoder (X.productAdjoint L R) = false) (ω : ℕ) (o : Option ℕ) :
    DecOutR closeL NT (X.vjoinE F ω o) := by
  cases o with
  | none => exact X.decOutR_idOpt (some ω)
  | some ω₂ => exact decOutR_currentSplitE (hpa _ _)

/-- Prepending a vacuum has no decoders outside the cores. -/
theorem decOutR_vprependE (htr : NT.decoder T.transportLabel = false)
    (hpa : ∀ L R, NT.decoder (X.productAdjoint L R) = false) (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    DecOutR closeL NT (X.vprependE F ws o s fb fa) := by
  cases o with
  | none => exact ⟨X.decOutR_idOpt _, X.decOutR_idOpt _⟩
  | some ω =>
    cases s with
    | true => exact ⟨X.decOutR_vjoinE hpa ω _, X.decOutR_idOpt _⟩
    | false =>
      exact decOutR_comp_of ⟨X.decOutR_idOpt _, X.decOutR_vjoinE hpa ω _⟩
        ⟨X.decOutR_tauOpt htr _ _, X.decOutR_idOpt _⟩

/-- The vacuum normal form has no decoders outside the cores. -/
theorem decOutR_vnormE (htr : NT.decoder T.transportLabel = false)
    (hpa : ∀ L R, NT.decoder (X.productAdjoint L R) = false) :
    ∀ fs : List (Option ℕ × Bool), DecOutR closeL NT (X.vnormE F ws fs)
  | [] => trivial
  | (_, _) :: fs => decOutR_comp_of (X.decOutR_vprependE htr hpa _ _ _ _)
      ⟨X.decOutR_idOpt _, decOutR_vnormE htr hpa fs⟩

variable (closeL NT) in
/-- **The payload of a node of the fusion with its decoders inside its islands**: its map has its coupons outside its
islands at labels of no decoder. -/
def PayDecOut (pay : NFPay K) : Prop :=
  DecOutR closeL NT pay.map

variable {pa : ℕ × Bool → ℕ} (htr : NT.decoder T.transportLabel = false)
  (hpa : ∀ L R, NT.decoder (X.productAdjoint L R) = false)

include htr in
/-- Rotating a payload keeps its decoders inside the cores. -/
theorem decOutR_rotPay (p : ℕ × Bool) (rest : List (ℕ × Bool)) {pay : NFPay K} (h : PayDecOut closeL NT pay) :
    PayDecOut closeL NT (X.rotPay F ws pa p rest pay) :=
  decOutR_rotPastE (X.decOutR_pairTransE htr _ _ _) h

omit [Field K] [StarRing K] in
/-- Capping a payload keeps its decoders inside the cores. -/
theorem decOutR_capNFPay (q' : ℕ × Bool) (L R : List (ℕ × Bool)) {pay : NFPay K} (h : PayDecOut closeL NT pay) :
    PayDecOut closeL NT (capNFPay F pa q' L R pay) :=
  decOutR_capAtE h

include htr hpa in
/-- The tensor of payloads keeps their decoders inside the cores. -/
theorem decOutR_tensorPay {pay₁ pay₂ : NFPay K} (h₁ : PayDecOut closeL NT pay₁) (h₂ : PayDecOut closeL NT pay₂) :
    PayDecOut closeL NT (X.tensorPay F ws pay₁ pay₂) :=
  decOutR_comp_of (X.decOutR_vnormE htr hpa _) ⟨h₁, h₂⟩

include htr in
/-- Iterated rotation keeps the decoders inside the cores. -/
theorem PayDecOut.rotKNF : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), PayDecOut closeL NT x.2 →
    PayDecOut closeL NT (X.rotKNF F ws pa k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, pay), h => by
    rw [FoldedExtraction.rotKNF]
    exact PayDecOut.rotKNF k _ (X.decOutR_rotPay htr p row h)

include htr hpa in
/-- Fusion keeps the decoders inside the cores. -/
theorem PayDecOut.fuseNF (p : ℕ × Bool) {x y : List (ℕ × Bool) × NFPay K} (hx : PayDecOut closeL NT x.2)
    (hy : PayDecOut closeL NT y.2) : PayDecOut closeL NT (X.fuseNF F ws pa p x y).2 :=
  decOutR_capNFPay _ _ _ (X.decOutR_tensorPay htr hpa (PayDecOut.rotKNF X htr _ y hy) (PayDecOut.rotKNF X htr _ x hx))

include htr in
/-- Capping a loop keeps the decoders inside the cores. -/
theorem PayDecOut.capLoopNF (p : ℕ × Bool) {x : List (ℕ × Bool) × NFPay K} (hx : PayDecOut closeL NT x.2) :
    PayDecOut closeL NT (X.capLoopNF F ws pa p x).2 :=
  decOutR_capNFPay _ _ _ (PayDecOut.rotKNF X htr _ x hx)

include htr hpa in
/-- An elimination step keeps the decoders inside the cores. -/
theorem PayDecOut.elimStepNF {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, PayDecOut closeL NT x.2) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, PayDecOut closeL NT x.2 := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact PayDecOut.fuseNF X htr hpa p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact PayDecOut.capLoopNF X htr p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

include htr hpa in
/-- Elimination keeps the decoders inside the cores. -/
theorem PayDecOut.eliminateNF :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, PayDecOut closeL NT x.2) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, PayDecOut closeL NT x.2
  | 0, _, h => h
  | k + 1, _, h => PayDecOut.eliminateNF k _ (PayDecOut.elimStepNF X htr hpa h)

include htr hpa in
/-- Closing the nodes keeps the decoders inside the cores. -/
theorem PayDecOut.closeNF : ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, PayDecOut closeL NT x.2) →
    PayDecOut closeL NT (X.closeNF F ws nodes).2
  | [], _ => trivial
  | x :: xs, h => X.decOutR_tensorPay htr hpa (h x List.mem_cons_self)
      (PayDecOut.closeNF xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The owner recipe of a payload has its decoders inside its islands** when its map has and its factors are no
decoders. -/
theorem decOutR_ownerRecipe {pay : NFPay K} (h : PayDecOut closeL NT pay)
    (hfb : ∀ ω, pay.fb = some ω → NT.decoder ω = false) (hfa : ∀ ω, pay.fa = some ω → NT.decoder ω = false) :
    DecOutR closeL NT (X.ownerRecipe F pay) :=
  decOutR_comp_of ⟨X.decOutR_vexprE hfb, X.decOutR_vexprE hfa⟩ h

/-- The second part of a factor split keeps the decoders inside the cores. -/
theorem decOutR_factorSplit {e : Recipe} (h : DecOutR closeL NT e) : DecOutR closeL NT (factorSplit e).2 := by
  cases e with
  | coupon l x y => trivial
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion with its decoders inside its islands**: a coupon node that is no vacuum is no
decoder, a vacuum starts as an identity, and an owner keeps its map, its first arm a juxtaposition. -/
theorem payDecOut_initPay {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ}
    (hcoup : ∀ l, v.1 = .inl l → l ∉ T.vacua true → l ∉ T.vacua false → NT.decoder l = false)
    (hrec : ∀ recipe, v.1 = .inr recipe → DecOutR closeL NT recipe) :
    PayDecOut closeL NT (initPay T F pa rowAddr i v) := by
  obtain ⟨kind, ports⟩ := v
  cases kind with
  | inl l =>
    by_cases ht : l ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl l, ports) =
          ⟨.identity (pa (ports.headD (0,false))), some l, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      trivial
    · by_cases hf : l ∈ T.vacua false
      · have e : initPay T F pa rowAddr i (.inl l, ports) =
            ⟨.identity (pa (ports.headD (0,false))), none, some l, 1⟩ := by
          simp [initPay, ht, hf]
        rw [e]
        trivial
      · have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
          simp [initPay, ht, hf]
        rw [e]
        exact hcoup l rfl ht hf
  | inr r =>
    have hI := hrec r rfl
    cases r with
    | comp f J₀ =>
      cases f with
      | tensor vb va =>
        obtain ⟨⟨hb, ha⟩, hJ⟩ := DecOutR.arms hI rfl
        exact decOutR_comp_of ⟨decOutR_factorSplit hb, decOutR_factorSplit ha⟩ hJ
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
/-- **The fused owner of a disk has its decoders inside its islands** (Lemmas 14.23 and 14.37) when the owners of its
disk have, its coupon nodes are no decoders, its factors are vacua of their shores, and the vacua, the transports and
the adjoint products are no decoders. -/
theorem fusedOwner_decOutR (X : T.FoldedExtraction) (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (htr : NT.decoder T.transportLabel = false)
    (hpa : ∀ L R, NT.decoder (X.productAdjoint L R) = false) (hvac : ∀ s, ∀ ω ∈ T.vacua s, NT.decoder ω = false)
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → NT.decoder l = false)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → DecOutR closeL NT recipe)
    (hfb : T.FactorOK true (X.fusedNode m O IO Bd).2.fb) (hfa : T.FactorOK false (X.fusedNode m O IO Bd).2.fa) :
    DecOutR closeL NT (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) := by
  have start : ∀ x ∈ X.fuseStart m O IO Bd, PayDecOut closeL NT x.2 := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact payDecOut_initPay (fun l hl _ _ => hcoup _ hvO l hl) (hrec _ hvO)
  have closed := PayDecOut.closeNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd) htr hpa _
    (PayDecOut.eliminateNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd)
      (pa := X.fusePA m O IO Bd) htr hpa IO.length _ start)
  refine X.decOutR_ownerRecipe (PayDecOut.rotKNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd)
    (pa := X.fusePA m O IO Bd) htr _ _ closed) (fun ω h => hvac true ω (hfb ω h)) (fun ω h => hvac false ω (hfa ω h))

end ReplayTable.FoldedExtraction

/-! ## The shapes -/

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne : ℕ → Bool}
  {closeL localL stripL leafL : ℕ → Bool} {n : ℕ} {S : CouponSignature n} {NT : NodeTables S}

/-- A recipe of occurrences, identities and caps has no decoder. -/
theorem decOutR_of_occTree : ∀ {r : Recipe}, r.OccTreeShape listOne NT.decoder → DecOutR closeL NT r
  | .coupon _ _ _, h => h.2
  | .identity _, _ => trivial
  | .cup _, h => h.elim
  | .cap _, _ => trivial
  | .comp _ _, h => decOutR_comp_of (decOutR_of_occTree h.1) (decOutR_of_occTree h.2)
  | .tensor _ _, h => ⟨decOutR_of_occTree h.1, decOutR_of_occTree h.2⟩

/-- **Every owner recipe with a shape of the route has its coupons outside its islands at labels of no decoder**
(Lemmas 14.22, 14.23 and 14.37) when the old labels and the transport label are no decoders:
the closure of the enlarged recipe of a retired island passes the island test, and the vacua and the adjoint products
are old labels. -/
theorem RouteRecipeShape.decOutR (F : IslandLabelFacts T closeL localL stripL leafL listOne)
    (hold : ∀ l ∈ T.oldLabels, NT.decoder l = false) (htr : NT.decoder T.transportLabel = false) :
    ∀ {r : Recipe}, RouteRecipeShape T X listOne NT.decoder r → DecOutR closeL NT r := by
  intro r h
  induction h with
  | occTree hs => exact decOutR_of_occTree hs
  | island s e ω src tgt ta ea ws ad N chartL gs _ _ _ hch hωd =>
    refine decOutR_comp_of ?_ (Or.inl (F.cl s chartL hch N))
    cases s
    · exact ⟨trivial, hωd⟩
    · exact ⟨hωd, trivial⟩
  | junction e₀ w => exact decOutR_comp_of ⟨trivial, trivial⟩ trivial
  | unglueLast _ hκ ih =>
    obtain ⟨⟨hvb, -⟩, hJ⟩ := DecOutR.arms ih rfl
    exact decOutR_comp_of ⟨hvb, trivial⟩ ⟨hJ, decOutR_comp_of ⟨hold _ hκ, trivial⟩ ⟨trivial, trivial⟩⟩
  | unglueFirst _ hκ ih =>
    obtain ⟨⟨-, hva⟩, hJ⟩ := DecOutR.arms ih rfl
    exact decOutR_comp_of ⟨trivial, hva⟩ ⟨decOutR_comp_of ⟨hold _ hκ, trivial⟩ ⟨trivial, trivial⟩, hJ⟩
  | fused m O IO Bd _ _ hfb hfa hcoupd ih =>
    exact ReplayTable.FoldedExtraction.fusedOwner_decOutR T X m O IO Bd htr
      (fun L R => hold _ (X.productAdjointOld L R).1) (fun s ω hω => hold ω (T.vacuaOld s ω hω)) hcoupd ih hfb hfa

end Shapes

/-! ## Respelling -/

section Respell

variable {n : ℕ} {S : CouponSignature n} {closeL : ℕ → Bool} {NT : NodeTables S} {ws ws' : WordProgram}

/-- **A respelled recipe has its decoders inside its islands** when the recipe has: respelling keeps the labels and
the island test. -/
theorem decOutR_of_respellRel : ∀ {r r' : Recipe}, Expr.RespellRel ws ws' r r' → DecOutR closeL NT r →
    DecOutR closeL NT r'
  | .coupon l s t, r', hrel, h => by
      obtain ⟨s', t', rfl, -, -⟩ := respell_coupon_inv hrel
      exact h
  | .identity _, r', hrel, _ => by
      obtain ⟨w', rfl⟩ := respell_identity_inv hrel
      trivial
  | .cup _, r', hrel, _ => by
      cases r' with
      | cup _ => trivial
      | _ => exact hrel.elim
  | .cap _, r', hrel, _ => by
      obtain ⟨w', rfl⟩ := respell_cap_inv hrel
      trivial
  | .comp f g, r', hrel, h => by
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_comp_inv hrel
      rcases h with hi | ⟨h₁, h₂⟩
      · exact Or.inl ((isIslandR_respell g g' hf).trans hi)
      · exact Or.inr ⟨decOutR_of_respellRel hf h₁, decOutR_of_respellRel hg h₂⟩
  | .tensor f g, r', hrel, h => by
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_tensor_inv hrel
      exact ⟨decOutR_of_respellRel hf h.1, decOutR_of_respellRel hg h.2⟩

end Respell

end SymPlGH.Record.Direct
