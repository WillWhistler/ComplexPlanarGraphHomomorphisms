module

public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Even.Direct.RecipeAnchorsShape

/-!
# The leaves of the owner recipes of the route follow decoder steps

Lemma 14.37 (the enlarged leaf `[Aᵛ] Z [A] → Z` after the decoder step at the
end of a chain), Lemma 14.22 (Section 42), Lemma 14.23.

Every owner recipe of a shape of the route (`RouteRecipeShape`) has its leaves after decoder steps (`LeafPatternOf`,
`leafPatternOf_routeRecipeShape`), when the leaf labels are of list `1`, the leaf label of an island shape is the label
of a leaf, and no old label, decoder, transport, adjoint product or vacuum of a current is a leaf label:

* the completed owners of the entrance, recipes of occurrences, have no coupon of list `1`;
* the enlarged recipe of a retired island has its leaves at the ends of its chains, after the decoder steps of its
  grafts (`leafPatternOf_islandJE`);
* a junction has no coupon, and an unglued owner adds an old coupon to parts of an owner of a shape;
* the fusion builds every map from the maps of its nodes by compositions and juxtapositions with the transports of the
  factors, their normalization and the identities, cups and caps of its words, none of them of a leaf label, and its
  factors are vacua of currents or factors of its nodes (`ReplayTable.FoldedExtraction.NFLeaf`,
  `leafPatternOf_fusedOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The pieces of the recipes -/

section Pieces

variable {decL leafL : ℕ → Bool}

/-- Identity expressions follow the leaf pattern. -/
theorem leafPatternOf_idsE (e₀ : ℕ) : ∀ as : List ℕ, LeafPatternOf decL leafL (idsE e₀ as)
  | [] => trivial
  | _ :: as => ⟨trivial, leafPatternOf_idsE e₀ as⟩

/-- The snake of the rotation of a node keeps the leaves of its map after their decoder steps, with a transport of no
leaf label. -/
theorem leafPatternOf_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (hT : LeafPatternOf decL leafL T)
    (hJ : LeafPatternOf decL leafL J) : LeafPatternOf decL leafL (rotPastE e₀ a a' us rs T J) :=
  leafPatternOf_comp (leafPatternOf_comp (leafPatternOf_comp
    (leafPatternOf_tensor (leafPatternOf_idsE e₀ us) trivial) (leafPatternOf_tensor hT trivial))
    (leafPatternOf_tensor trivial (leafPatternOf_tensor hJ trivial)))
    (leafPatternOf_tensor trivial (leafPatternOf_tensor (leafPatternOf_idsE e₀ rs) trivial))

/-- Capping keeps the leaf pattern. -/
theorem leafPatternOf_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (hJ : LeafPatternOf decL leafL J) :
    LeafPatternOf decL leafL (capAtE e₀ a' ls rs J) :=
  leafPatternOf_comp hJ (leafPatternOf_tensor (leafPatternOf_idsE e₀ ls)
    (leafPatternOf_tensor trivial (leafPatternOf_idsE e₀ rs)))

/-- A cup snake with a non-leaf label follows the leaf pattern. -/
theorem leafPatternOf_cupSnake {κ e₀ w z : ℕ} (hκ : leafL κ = false) :
    LeafPatternOf decL leafL (cupSnake κ e₀ w z) :=
  leafPatternOf_comp (leafPatternOf_tensor hκ trivial) (leafPatternOf_tensor trivial trivial)

/-- The island vacua with a non-leaf vacuum follow the leaf pattern. -/
theorem leafPatternOf_islandVacua (s : Bool) {e ω src tgt : ℕ} (hω : leafL ω = false) :
    LeafPatternOf decL leafL (islandVacua s e (.coupon ω src tgt)) := by
  cases s
  · exact leafPatternOf_tensor trivial hω
  · exact leafPatternOf_tensor hω trivial

end Pieces

/-! ## The enlarged recipe of an island -/

section Island

variable {decL leafL : ℕ → Bool} (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ)
  (A : ℕ)

/-- **The leaf of a graft follows its decoder step** (Lemma 14.37). -/
theorem leafPatternOf_enlargedLeaf {dec j : ℕ} (hdec : decL dec = true) (hdl : leafL dec = false) :
    LeafPatternOf decL leafL (ta.enlargedLeaf ea ws lab A dec j) :=
  Or.inr ⟨ta.dualStrand, ta.strand, dec, ta.empty, ta.decWord j, ta.input j, lab (.dl A (ws.word (ta.input j))),
    ea.leafIn j, ta.empty, hdec, hdl, rfl⟩

variable {ta ea ws lab A}

/-- An enlarged branch with an admissible decoder follows the leaf pattern. -/
theorem leafPatternOf_enlargedBranch (hsl : ∀ Y, leafL (lab (.sl A Y)) = false) {dec j : ℕ} (hdec : decL dec = true)
    (hdl : leafL dec = false) : ∀ (k : ℕ) (links : List StripLink),
      LeafPatternOf decL leafL (ta.enlargedBranch ea ws lab A dec j k links)
  | _, [] => leafPatternOf_enlargedLeaf ta ea ws lab A hdec hdl
  | k, _ :: rest => leafPatternOf_comp (hsl _)
      (leafPatternOf_tensor trivial (leafPatternOf_tensor (leafPatternOf_enlargedBranch hsl hdec hdl (k + 1) rest)
        trivial))

/-- An enlarged comb with admissible decoders follows the leaf pattern. -/
theorem leafPatternOf_enlargedComb (hsl : ∀ Y, leafL (lab (.sl A Y)) = false) (hdp : leafL (lab (.dp A)) = false)
    (hgs : ∀ dec : ℕ, decL dec = true → leafL dec = false) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (∀ g ∈ gs, decL g.decoder = true) →
      LeafPatternOf decL leafL (ta.enlargedComb ea ws lab A j gs)
  | _, [], _ => trivial
  | _, [g], h => leafPatternOf_enlargedBranch hsl (h g List.mem_cons_self) (hgs _ (h g List.mem_cons_self)) 0 g.links
  | j, g :: g' :: gs, h => leafPatternOf_comp hdp (leafPatternOf_tensor
      (leafPatternOf_enlargedBranch hsl (h g List.mem_cons_self) (hgs _ (h g List.mem_cons_self)) 0 g.links)
      (leafPatternOf_enlargedComb hsl hdp hgs (j + 1) (g' :: gs) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')))

/-- **The leaves of the enlarged recipe of an island follow the decoder steps of its grafts** (Lemma 14.37). -/
theorem leafPatternOf_islandJE {ad : IslandAddrs} {N chartL : ℕ} {gs : List GraftedDecoder}
    (hcl : leafL (lab (.cl A N chartL)) = false) (hcu : leafL (lab (.cu A)) = false)
    (hdp : leafL (lab (.dp A)) = false) (hsl : ∀ Y, leafL (lab (.sl A Y)) = false)
    (hgs : ∀ dec : ℕ, decL dec = true → leafL dec = false) (hdecs : ∀ g ∈ gs, decL g.decoder = true) :
    LeafPatternOf decL leafL (islandJE ta ea ws lab A ad N chartL gs) :=
  leafPatternOf_comp hcl (leafPatternOf_comp hcu (leafPatternOf_enlargedComb hsl hdp hgs 0 gs hdecs))

end Island

/-! ## The fusion -/

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {decL leafL : ℕ → Bool}

variable (decL leafL) in
/-- **A node of the fusion with its leaves after decoder steps**: its map has its leaves after decoder steps and its
factors are of no leaf label. -/
def NFLeaf (x : List (ℕ × Bool) × NFPay K) : Prop :=
  LeafPatternOf decL leafL x.2.map ∧ (∀ ω, x.2.fb = some ω → leafL ω = false) ∧
    ∀ ω, x.2.fa = some ω → leafL ω = false

/-- The optional transition follows the leaf pattern. -/
theorem leafPatternOf_tauOpt (htl : leafL T.transportLabel = false) (x : ℕ) (o : Option ℕ) :
    LeafPatternOf decL leafL (X.tauOpt F ws x o) :=
  leafPatternOf_of_free _ fun c hc => by rw [triples_tauOpt x o c hc]; exact htl

/-- The optional identity follows the leaf pattern. -/
theorem leafPatternOf_idOpt (o : Option ℕ) : LeafPatternOf decL leafL (X.idOpt F o) := by
  cases o <;> exact trivial

/-- The pair transition follows the leaf pattern. -/
theorem leafPatternOf_pairTransE (htl : leafL T.transportLabel = false) (x : ℕ) (fb fa : Option ℕ) :
    LeafPatternOf decL leafL (X.pairTransE F ws x fb fa) :=
  leafPatternOf_comp (leafPatternOf_tensor (leafPatternOf_idOpt (X := X) (F := F) _) (leafPatternOf_tauOpt htl x fa))
    (leafPatternOf_tensor (leafPatternOf_tauOpt htl x fb) (leafPatternOf_idOpt (X := X) (F := F) _))

/-- Joining a vacuum follows the leaf pattern. -/
theorem leafPatternOf_vjoinE (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) (ω : ℕ) (o : Option ℕ) :
    LeafPatternOf decL leafL (X.vjoinE F ω o) := by
  cases o with
  | none => exact leafPatternOf_idOpt (X := X) (F := F) (some ω)
  | some ω₂ =>
      exact leafPatternOf_comp (leafPatternOf_tensor (leafPatternOf_idsE _ _) (hpa _ _))
        (leafPatternOf_tensor trivial (leafPatternOf_idsE _ _))

/-- Prepending a vacuum follows the leaf pattern. -/
theorem leafPatternOf_vprependE (htl : leafL T.transportLabel = false)
    (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    LeafPatternOf decL leafL (X.vprependE F ws o s fb fa) := by
  cases o with
  | none =>
      exact leafPatternOf_tensor (leafPatternOf_idOpt (X := X) (F := F) _)
        (leafPatternOf_idOpt (X := X) (F := F) _)
  | some ω =>
      cases s with
      | true =>
          exact leafPatternOf_tensor (leafPatternOf_vjoinE hpa ω _) (leafPatternOf_idOpt (X := X) (F := F) _)
      | false =>
          exact leafPatternOf_comp (leafPatternOf_tensor (leafPatternOf_idOpt (X := X) (F := F) _)
              (leafPatternOf_vjoinE hpa ω _))
            (leafPatternOf_tensor (leafPatternOf_tauOpt htl _ _) (leafPatternOf_idOpt (X := X) (F := F) _))

/-- The vacuum normal form follows the leaf pattern. -/
theorem leafPatternOf_vnormE (htl : leafL T.transportLabel = false)
    (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) :
    ∀ fs : List (Option ℕ × Bool), LeafPatternOf decL leafL (X.vnormE F ws fs)
  | [] => trivial
  | (o, s) :: fs => leafPatternOf_comp (leafPatternOf_vprependE htl hpa o s _ _)
      (leafPatternOf_tensor (leafPatternOf_idOpt (X := X) (F := F) _) (leafPatternOf_vnormE htl hpa fs))

/-- The crossing factor of a non-leaf vacuum is not a leaf. -/
theorem leafFree_crossF (hvo : ∀ N, leafL (X.vacuumOf N) = false) (Xw : Word) {o : Option ℕ}
    (h : ∀ ω, o = some ω → leafL ω = false) :
    ∀ ω, X.crossF Xw o = some ω → leafL ω = false := by
  intro ω hω
  by_cases hX : Xw = []
  · rw [hX, X.crossF_nil] at hω
    exact h ω hω
  rw [X.crossF_of_ne hX] at hω
  cases o with
  | none => cases hω
  | some ω₀ =>
      simp only [Option.map_some, Option.some.injEq] at hω
      rw [← hω]
      exact hvo _

/-- The vacuum join factor of a non-leaf vacuum is not a leaf. -/
theorem leafFree_vjoinF (hvo : ∀ N, leafL (X.vacuumOf N) = false) (ω : ℕ) {o : Option ℕ} (hω : leafL ω = false) :
    ∀ ω', X.vjoinF ω o = some ω' → leafL ω' = false := by
  intro ω' h
  cases o with
  | none =>
      simp only [vjoinF, Option.some.injEq] at h
      rw [← h]
      exact hω
  | some ω₂ =>
      simp only [vjoinF, Option.some.injEq] at h
      rw [← h]
      exact hvo _

/-- The vacuum normal form factors of non-leaf vacua are not leaves. -/
theorem leafFree_vnormF (hvo : ∀ N, leafL (X.vacuumOf N) = false) :
    ∀ fs : List (Option ℕ × Bool), (∀ p ∈ fs, ∀ ω, p.1 = some ω → leafL ω = false) →
    (∀ ω, (X.vnormF F ws fs).1 = some ω → leafL ω = false) ∧ ∀ ω, (X.vnormF F ws fs).2 = some ω → leafL ω = false
  | [], _ => ⟨fun _ h => (by simp [vnormF] at h), fun _ h => (by simp [vnormF] at h)⟩
  | (o, s) :: fs, h => by
      obtain ⟨h1, h2⟩ := leafFree_vnormF hvo fs fun p hp => h p (List.mem_cons_of_mem _ hp)
      have ho : ∀ ω, o = some ω → leafL ω = false := fun ω hω => h (o, s) List.mem_cons_self ω hω
      simp only [vnormF]
      cases o with
      | none => exact ⟨h1, h2⟩
      | some ω =>
          cases s with
          | true => exact ⟨leafFree_vjoinF hvo ω (ho ω rfl), h2⟩
          | false => exact ⟨leafFree_crossF hvo _ h1, leafFree_vjoinF hvo ω (ho ω rfl)⟩

/-- **The rotation of the first port of a node keeps its leaves after decoder steps.** -/
theorem NFLeaf.rot (htl : leafL T.transportLabel = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false) {p : ℕ × Bool}
    {rest : List (ℕ × Bool)} {pay : NFPay K} (h : NFLeaf decL leafL (p :: rest, pay)) :
    NFLeaf decL leafL (rest ++ [p], X.rotPay F ws pa p rest pay) :=
  ⟨leafPatternOf_rotPastE (leafPatternOf_pairTransE htl _ _ _) h.1, leafFree_crossF hvo _ h.2.1,
    leafFree_crossF hvo _ h.2.2⟩

omit [Field K] [StarRing K] in
/-- Capping keeps a normal form node in the leaf pattern. -/
theorem NFLeaf.cap {q' : ℕ × Bool} {L R row₀ row : List (ℕ × Bool)} {pay : NFPay K}
    (h : NFLeaf decL leafL (row₀, pay)) : NFLeaf decL leafL (row, capNFPay F pa q' L R pay) :=
  ⟨leafPatternOf_capAtE h.1, h.2.1, h.2.2⟩

/-- The tensor keeps normal form nodes in the leaf pattern. -/
theorem NFLeaf.tensor (htl : leafL T.transportLabel = false) (hpa : ∀ L R, leafL (X.productAdjoint L R) = false)
    (hvo : ∀ N, leafL (X.vacuumOf N) = false) {x y : List (ℕ × Bool) × NFPay K} (hx : NFLeaf decL leafL x)
    (hy : NFLeaf decL leafL y) :
    NFLeaf decL leafL (x.1 ++ y.1, X.tensorPay F ws x.2 y.2) := by
  have hfs : ∀ p ∈ [(x.2.fb, true), (x.2.fa, false), (y.2.fb, true), (y.2.fa, false)], ∀ ω, p.1 = some ω →
      leafL ω = false := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hx.2.1
    · exact hx.2.2
    · exact hy.2.1
    · exact hy.2.2
  obtain ⟨h1, h2⟩ := leafFree_vnormF (F := F) (ws := ws) hvo _ hfs
  exact ⟨leafPatternOf_comp (leafPatternOf_vnormE htl hpa _) (leafPatternOf_tensor hx.1 hy.1), h1, h2⟩

/-- Iterated rotation keeps a normal form node in the leaf pattern. -/
theorem NFLeaf.rotK (htl : leafL T.transportLabel = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), NFLeaf decL leafL x →
    NFLeaf decL leafL (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (_ :: _, _), h => NFLeaf.rotK htl hvo k _ (NFLeaf.rot htl hvo h)

/-- Fusion keeps normal form nodes in the leaf pattern. -/
theorem NFLeaf.fuseNF (htl : leafL T.transportLabel = false) (hpa : ∀ L R, leafL (X.productAdjoint L R) = false)
    (hvo : ∀ N, leafL (X.vacuumOf N) = false) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    (hx : NFLeaf decL leafL x)
    (hy : NFLeaf decL leafL y) : NFLeaf decL leafL (X.fuseNF F ws pa p x y) :=
  NFLeaf.cap (NFLeaf.tensor htl hpa hvo (NFLeaf.rotK htl hvo _ y hy) (NFLeaf.rotK htl hvo _ x hx))

/-- Capping a loop keeps a normal form node in the leaf pattern. -/
theorem NFLeaf.capLoopNF (htl : leafL T.transportLabel = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false)
    {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K} (hx : NFLeaf decL leafL x) :
    NFLeaf decL leafL (X.capLoopNF F ws pa p x) :=
  NFLeaf.cap (NFLeaf.rotK htl hvo _ x hx)

/-- An elimination step keeps the nodes in the leaf pattern. -/
theorem NFLeaf.elimStep (htl : leafL T.transportLabel = false) (hpa : ∀ L R, leafL (X.productAdjoint L R) = false)
    (hvo : ∀ N, leafL (X.vacuumOf N) = false) {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, NFLeaf decL leafL x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, NFLeaf decL leafL x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NFLeaf.fuseNF htl hpa hvo (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NFLeaf.capLoopNF htl hvo (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- Elimination keeps the nodes in the leaf pattern. -/
theorem NFLeaf.eliminate (htl : leafL T.transportLabel = false)
    (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)),
    (∀ x ∈ nodes, NFLeaf decL leafL x) → ∀ x ∈ X.eliminateNF F ws pa k nodes, NFLeaf decL leafL x
  | 0, _, h => h
  | k + 1, _, h => NFLeaf.eliminate htl hpa hvo k _ (NFLeaf.elimStep htl hpa hvo h)

/-- Closing the nodes keeps them in the leaf pattern. -/
theorem NFLeaf.closeNF (htl : leafL T.transportLabel = false) (hpa : ∀ L R, leafL (X.productAdjoint L R) = false)
    (hvo : ∀ N, leafL (X.vacuumOf N) = false) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, NFLeaf decL leafL x) →
    NFLeaf decL leafL (X.closeNF F ws nodes)
  | [], _ => ⟨trivial, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | x :: xs, h => NFLeaf.tensor htl hpa hvo (h x List.mem_cons_self)
      (NFLeaf.closeNF htl hpa hvo xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The map left in place of an open factor keeps the leaves after their decoder steps, and the factor is of no leaf
label. -/
theorem leafPatternOf_factorSplit {e : Expr} (h : LeafPatternOf decL leafL e) :
    LeafPatternOf decL leafL (factorSplit e).2 ∧ ∀ ω, (factorSplit e).1 = some ω → leafL ω = false := by
  cases e with
  | coupon l x y =>
      refine ⟨trivial, fun ω hω => ?_⟩
      simp only [factorSplit, Option.some.injEq] at hω
      rw [← hω]
      exact h
  | identity w => exact ⟨trivial, fun _ h' => nomatch h'⟩
  | cup w => exact ⟨trivial, fun _ h' => nomatch h'⟩
  | cap w => exact ⟨trivial, fun _ h' => nomatch h'⟩
  | comp f g => exact ⟨h, fun _ h' => nomatch h'⟩
  | tensor f g => exact ⟨h, fun _ h' => nomatch h'⟩

/-- **A node of the disk starts the fusion with its leaves after decoder steps** (Section 14): a vacuum and a coupon
node of no leaf label, an owner whose recipe has its leaves after decoder steps. -/
theorem NFLeaf.init {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ} (hcoup : ∀ l, v.1 = .inl l → leafL l = false)
    (hown : ∀ r, v.1 = .inr r → LeafPatternOf decL leafL r) : NFLeaf decL leafL (v.2, initPay T F pa rowAddr i v) := by
  obtain ⟨kind, ports⟩ := v
  cases kind with
  | inl l =>
      have hl := hcoup l rfl
      by_cases ht : l ∈ T.vacua true
      · have e : initPay T F pa rowAddr i (.inl l, ports) =
            ⟨.identity (pa (ports.headD (0, false))), some l, none, 1⟩ := by simp [initPay, ht]
        rw [e]
        exact ⟨trivial, fun ω hω => (by simp only [Option.some.injEq] at hω; rw [← hω]; exact hl),
          fun _ h => (by simp at h)⟩
      · by_cases hf : l ∈ T.vacua false
        · have e : initPay T F pa rowAddr i (.inl l, ports) =
              ⟨.identity (pa (ports.headD (0, false))), none, some l, 1⟩ := by simp [initPay, ht, hf]
          rw [e]
          exact ⟨trivial, fun _ h => (by simp at h),
            fun ω hω => (by simp only [Option.some.injEq] at hω; rw [← hω]; exact hl)⟩
        · have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
            simp [initPay, ht, hf]
          rw [e]
          exact ⟨hl, fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  | inr r =>
      have hr := hown r rfl
      have plain : ∀ r' : Expr, (∀ vb va J₀, r' ≠ .comp (.tensor vb va) J₀) →
          initPay T F pa rowAddr i (.inr r', ports) = ⟨r', none, none, 1⟩ := by
        intro r' h'
        rcases r' with _ | _ | _ | _ | ⟨f, g⟩ | _
        · rfl
        · rfl
        · rfl
        · rfl
        · rcases f with _ | _ | _ | _ | _ | ⟨vb, va⟩
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact absurd rfl (h' vb va g)
        · rfl
      by_cases hshape : ∃ vb va J₀, r = .comp (.tensor vb va) J₀
      · obtain ⟨vb, va, J₀, rfl⟩ := hshape
        have e : initPay T F pa rowAddr i (.inr (.comp (.tensor vb va) J₀), ports) =
            ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀, (factorSplit vb).1, (factorSplit va).1, 1⟩ :=
          rfl
        rw [e]
        rcases hr with ⟨⟨hb, ha⟩, hJ⟩ | ⟨d, st, dec, x, dw, inp, l, y, e', hdec, hdl, he⟩
        · obtain ⟨hb1, hb2⟩ := leafPatternOf_factorSplit hb
          obtain ⟨ha1, ha2⟩ := leafPatternOf_factorSplit ha
          exact ⟨leafPatternOf_comp (leafPatternOf_tensor hb1 ha1) hJ, hb2, ha2⟩
        · simp only [leafPatternE, Expr.comp.injEq, Expr.tensor.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          exact ⟨Or.inr ⟨d, st, dec, x, dw, inp, l, y, e', hdec, hdl, rfl⟩, fun _ h => (by simp [factorSplit] at h),
            fun _ h => (by simp [factorSplit] at h)⟩
      · rw [plain r fun vb va J₀ h => hshape ⟨vb, va, J₀, h⟩]
        exact ⟨hr, fun _ h => (by simp at h), fun _ h => (by simp at h)⟩

/-- **The owner of a node with its leaves after decoder steps** has them after decoder steps: the vacuum coupons of its
factors are of no leaf label. -/
theorem leafPatternOf_ownerRecipe {x : List (ℕ × Bool) × NFPay K} (hx : NFLeaf decL leafL x) :
    LeafPatternOf decL leafL (X.ownerRecipe F x.2) := by
  have hv : ∀ o : Option ℕ, (∀ ω, o = some ω → leafL ω = false) → LeafPatternOf decL leafL (X.vexprE F o) := by
    intro o h
    cases o with
    | none => trivial
    | some ω => exact h ω rfl
  exact leafPatternOf_comp (leafPatternOf_tensor (hv _ hx.2.1) (hv _ hx.2.2)) hx.1

/-- **The owner the fusion writes has its leaves after decoder steps** (Section 14), when the coupon nodes of the
disk are of no leaf label and the recipes of its owners have their leaves after decoder steps. -/
theorem leafPatternOf_fusedOwner (htl : leafL T.transportLabel = false)
    (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false) (m : Macro)
    (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → leafL l = false)
    (hown : ∀ v ∈ O, ∀ r, v.1 = .inr r → LeafPatternOf decL leafL r) :
    LeafPatternOf decL leafL (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) := by
  have hstart : ∀ x ∈ X.fuseStart m O IO Bd, NFLeaf decL leafL x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    exact NFLeaf.init (hcoup _ (List.getElem_mem hi)) (hown _ (List.getElem_mem hi))
  exact leafPatternOf_ownerRecipe (NFLeaf.rotK htl hvo _ _
    (NFLeaf.closeNF htl hpa hvo _ (NFLeaf.eliminate htl hpa hvo _ _ hstart)))

end ReplayTable.FoldedExtraction

/-! ## The shapes of the route -/

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {decL leafL : ℕ → Bool}

/-- **Every owner recipe of a shape of the route has its leaves after decoder steps** (Lemmas 14.22, 14.23 and 14.37):
when the leaf labels are of list `1`, the only island shapes of a leaf label are the leaves, the
decoders are decoder labels of no leaf label, and no old label, transport, adjoint product or vacuum of a current is a
leaf label. -/
theorem leafPatternOf_routeRecipeShape (hlist : ∀ l, leafL l = true → listOne l = true)
    (hkind : ∀ sh, leafL (T.islandLabel sh) = true → ∃ a Z, sh = .dl a Z)
    (hdecL : ∀ s, ∀ dec ∈ T.decoders s, decL dec = true) (hdecLeaf : ∀ dec, decL dec = true → leafL dec = false)
    (hold : ∀ l ∈ T.oldLabels, leafL l = false) (htl : leafL T.transportLabel = false)
    (hpa : ∀ L R, leafL (X.productAdjoint L R) = false) (hvo : ∀ N, leafL (X.vacuumOf N) = false) :
    ∀ {r : Expr}, RouteRecipeShape T X listOne decoder r → LeafPatternOf decL leafL r := by
  have hfree : ∀ l, listOne l = false → leafL l = false := fun l h => by
    cases hl : leafL l
    · rfl
    · rw [hlist l hl] at h
      cases h
  have hisl : ∀ sh, (∀ a Z, sh ≠ .dl a Z) → leafL (T.islandLabel sh) = false := fun sh hsh => by
    cases hl : leafL (T.islandLabel sh)
    · rfl
    · obtain ⟨a, Z, rfl⟩ := hkind sh hl
      exact absurd rfl (hsh a Z)
  intro r h
  induction h with
  | occTree hocc =>
      rename_i r'
      refine leafPatternOf_of_free r' fun c hc => ?_
      have occ : ∀ e : Expr, e.OccTreeShape listOne decoder → ∀ c ∈ recipeTriples e, listOne c.1 = false := by
        intro e
        induction e with
        | coupon l x y =>
            intro he c hc
            rw [recipeTriples, List.mem_singleton] at hc
            rw [hc]
            exact he.1
        | identity w => intro _ c hc; exact absurd hc List.not_mem_nil
        | cup w => intro he; exact he.elim
        | cap w => intro _ c hc; exact absurd hc List.not_mem_nil
        | comp f g ihf ihg =>
            intro he c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact ihf he.1 c hc
            · exact ihg he.2 c hc
        | tensor f g ihf ihg =>
            intro he c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact ihf he.1 c hc
            · exact ihg he.2 c hc
      exact hfree _ (occ r' hocc c hc)
  | island s e ω src tgt ta ea ws ad N chartL gs hω hgs _ _ =>
      refine leafPatternOf_comp (leafPatternOf_islandVacua s (hfree ω hω)) (leafPatternOf_islandJE
        (hisl _ fun _ _ h => nomatch h) (hisl _ fun _ _ h => nomatch h) (hisl _ fun _ _ h => nomatch h)
        (fun _ => hisl _ fun _ _ h => nomatch h) hdecLeaf fun g hg => hdecL s _ (hgs g hg))
  | junction e₀ w => exact leafPatternOf_comp (leafPatternOf_tensor trivial trivial) trivial
  | unglueLast _ hκ ih =>
      rcases ih with ⟨⟨hb, -⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, he⟩
      · exact leafPatternOf_comp (leafPatternOf_tensor hb trivial)
          (leafPatternOf_tensor hJ (leafPatternOf_cupSnake (hold _ hκ)))
      · simp only [leafPatternE, Expr.comp.injEq, Expr.tensor.injEq] at he
        obtain ⟨⟨-, he⟩, -⟩ := he
        cases he
  | unglueFirst _ hκ ih =>
      rcases ih with ⟨⟨-, ha⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, he⟩
      · exact leafPatternOf_comp (leafPatternOf_tensor trivial ha)
          (leafPatternOf_tensor (leafPatternOf_cupSnake (hold _ hκ)) hJ)
      · simp only [leafPatternE, Expr.comp.injEq, Expr.tensor.injEq] at he
        obtain ⟨⟨he, -⟩, -⟩ := he
        cases he
  | fused m O IO Bd hcoup _ _ _ _ ih =>
      exact ReplayTable.FoldedExtraction.leafPatternOf_fusedOwner htl hpa hvo m O IO Bd
        (fun v hv l hl => hfree l (hcoup v hv l hl)) ih

end Shapes

end SymPlGH.Record.Direct
