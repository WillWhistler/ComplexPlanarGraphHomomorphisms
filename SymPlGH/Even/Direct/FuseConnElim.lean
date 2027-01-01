module

public import SymPlGH.Even.Direct.FuseConnNF
public import SymPlGH.Even.Direct.White.WhitePetalFuseClose

@[expose] public section

attribute [local simp] Function.swap

/-!
# The strands of the fusion through its elimination

Lemma 14.23 (the fusion of a disk is a planar elimination of its nodes) and
Lemma 14.23.

Two slots are joined through the disk during its elimination when a chain of joins of the nodes at the start and of
letters of eliminated ribbons, read at their two ends, connects them (`ElimJoin`). Every node of the elimination joins
the slots of its row joined through the disk, and no slot of its row is joined through the disk to a slot of another
node (`ElimJoins`). The nodes at the start have this property (`elimJoins_start`), and a fusion or a cap keeps it
(`elimJoins_fuse`, `elimJoins_cap`): a chain through the new ribbon alternates between chains of the old joins, each
inside one of the nodes it meets, and letters of the ribbon (`eqvGen_merge`). So the nodes left by the elimination join
the slots joined through the disk (`elimJoins_eliminate`), and so does their juxtaposition (`nfConn_closeNF`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## A chain through new links -/

/-- **A chain of joins through new links** (Section 14): when every new link is an old join or a link `E` between two
points of `C`, and the old joins and the links between points of `C` are joins `Q`, a chain of new links keeps meeting
`C` through old joins, joins by `Q` the points of `C` it meets at its ends, and is a chain of old joins when it does not
meet `C`. -/
theorem eqvGen_merge {α : Type} {R R' E Q : α → α → Prop} {C : α → Prop}
    (hR' : ∀ a b, R' a b → R a b ∨ E a b) (hQs : ∀ a b, Q a b → Q b a) (hQt : ∀ a b c, Q a b → Q b c → Q a c)
    (hKO : ∀ a b, C a → C b → Relation.EqvGen R a b → Q a b) (hE : ∀ a b, E a b → C a ∧ C b ∧ Q a b)
    {a b : α} (h : Relation.EqvGen R' a b) :
    ((∃ a', C a' ∧ Relation.EqvGen R a a') ↔ (∃ b', C b' ∧ Relation.EqvGen R b b')) ∧
      (∀ a' b', C a' → C b' → Relation.EqvGen R a a' → Relation.EqvGen R b b' → Q a' b') ∧
      ((¬ ∃ a', C a' ∧ Relation.EqvGen R a a') → Relation.EqvGen R a b) := by
  induction h with
  | rel a b hab =>
      rcases hR' a b hab with hr | he
      · refine ⟨⟨fun ⟨a', ha', h⟩ => ⟨a', ha', ?_⟩, fun ⟨b', hb', h⟩ => ⟨b', hb', ?_⟩⟩,
          fun a' b' ha' hb' h₁ h₂ => hKO a' b' ha' hb' ?_, fun _ => Relation.EqvGen.rel _ _ hr⟩
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hr)) h
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr) h
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁)
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr) h₂)
      · obtain ⟨ca, cb, q⟩ := hE a b he
        refine ⟨⟨fun _ => ⟨b, cb, Relation.EqvGen.refl _⟩, fun _ => ⟨a, ca, Relation.EqvGen.refl _⟩⟩,
          fun a' b' ha' hb' h₁ h₂ => hQt _ _ _ (hKO a' a ha' ca (Relation.EqvGen.symm _ _ h₁))
            (hQt _ _ _ q (hKO b b' cb hb' h₂)), fun hn => absurd ⟨a, ca, Relation.EqvGen.refl _⟩ hn⟩
  | refl a =>
      exact ⟨Iff.rfl, fun a' b' ha' hb' h₁ h₂ => hKO a' b' ha' hb'
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂), fun _ => Relation.EqvGen.refl _⟩
  | symm a b _ ih =>
      exact ⟨ih.1.symm, fun a' b' ha' hb' h₁ h₂ => hQs _ _ (ih.2.1 b' a' hb' ha' h₂ h₁),
        fun hn => Relation.EqvGen.symm _ _ (ih.2.2 fun h => hn (ih.1.mp h))⟩
  | trans a b c _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun a' c' ha' hc' h₁ h₃ => ?_, fun hn => ?_⟩
      · obtain ⟨b', hb', h₂⟩ := ih₁.1.mp ⟨a', ha', h₁⟩
        exact hQt _ _ _ (ih₁.2.1 a' b' ha' hb' h₁ h₂) (ih₂.2.1 b' c' hb' hc' h₂ h₃)
      · exact Relation.EqvGen.trans _ _ _ (ih₁.2.2 hn) (ih₂.2.2 fun hb => hn (ih₁.1.mpr hb))

/-! ## Lists of rows without repeated ports -/

/-- A function with no repeats on a flat map has no repeats on each member. -/
theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} {L : List α} (nd : (L.flatMap f).Nodup) {w : α}
    (hw : w ∈ L) : (f w).Nodup := by
  induction L with
  | nil => cases hw
  | cons x L ih =>
      rw [List.flatMap_cons, List.nodup_append] at nd
      rcases List.mem_cons.mp hw with rfl | hw
      · exact nd.1
      · exact ih nd.2.1 hw

/-- **Two members of a list without repeated points sharing a point are equal.** -/
theorem eq_of_mem_flatMap_of_nodup {α β : Type} {f : α → List β} {L : List α} (nd : (L.flatMap f).Nodup)
    {w w' : α} (hw : w ∈ L) (hw' : w' ∈ L) {q : β} (hq : q ∈ f w) (hq' : q ∈ f w') : w = w' := by
  induction L with
  | nil => cases hw
  | cons x L ih =>
      rw [List.flatMap_cons, List.nodup_append] at nd
      rcases List.mem_cons.mp hw with rfl | hwL <;> rcases List.mem_cons.mp hw' with rfl | hwL'
      · rfl
      · exact absurd rfl (nd.2.2 q hq q (List.mem_flatMap.mpr ⟨w', hwL', hq'⟩))
      · exact absurd rfl (nd.2.2 q hq' q (List.mem_flatMap.mpr ⟨w, hwL, hq⟩))
      · exact ih nd.2.1 hwL hwL'

/-- A slot of the flattened rows is a slot of one of the rows. -/
theorem mem_fuseRowSlots_flatMap {α : Type} {word : ℕ → Word} {L : List (List (ℕ × Bool) × α)}
    {b : (ℕ × Bool) × ℕ} : b ∈ fuseRowSlots word (L.flatMap Prod.fst) ↔ ∃ w ∈ L, b ∈ fuseRowSlots word w.1 := by
  simp only [mem_fuseRowSlots, List.mem_flatMap]
  constructor
  · rintro ⟨⟨w, hw, hb⟩, hl⟩
    exact ⟨w, hw, hb, hl⟩
  · rintro ⟨w, hw, hb, hl⟩
    exact ⟨⟨w, hw, hb⟩, hl⟩

/-! ## The joins of a node between its slots -/

section NFConnFacts

variable {K : Type} {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {word : ℕ → Word}

/-- Connection in a normal form node is symmetric. -/
theorem NFConn.symm {x : List (ℕ × Bool) × NFPay K} {a b : (ℕ × Bool) × ℕ}
    (h : NFConn ws listOne tsrc word x a b) : NFConn ws listOne tsrc word x b a := by
  obtain ⟨j, j', hj, hj', hc⟩ := h
  exact ⟨j', j, hj', hj, Relation.EqvGen.symm _ _ hc⟩

/-- Connection in a normal form node is transitive. -/
theorem NFConn.trans {x : List (ℕ × Bool) × NFPay K} (nd : (fuseRowSlots word x.1).Nodup)
    {a b c : (ℕ × Bool) × ℕ} (h₁ : NFConn ws listOne tsrc word x a b) (h₂ : NFConn ws listOne tsrc word x b c) :
    NFConn ws listOne tsrc word x a c := by
  obtain ⟨j, j₁, hj, hj₁, hc₁⟩ := h₁
  obtain ⟨j₂, j', hj₂, hj', hc₂⟩ := h₂
  have e : j₁ = j₂ := by
    rw [← idxOf_eq_of_getElem? nd hj₁, ← idxOf_eq_of_getElem? nd hj₂]
  subst e
  exact ⟨j, j', hj, hj', Relation.EqvGen.trans _ _ _ hc₁ hc₂⟩

/-- Every slot of a normal form node is connected to itself. -/
theorem NFConn.refl {x : List (ℕ × Bool) × NFPay K} {a : (ℕ × Bool) × ℕ} (ha : a ∈ fuseRowSlots word x.1) :
    NFConn ws listOne tsrc word x a a := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
  exact ⟨j, j, List.getElem?_eq_some_iff.mpr ⟨hj, e⟩, List.getElem?_eq_some_iff.mpr ⟨hj, e⟩,
    Relation.EqvGen.refl _⟩

/-- The left end of a connection is a slot of the node. -/
theorem NFConn.mem_left {x : List (ℕ × Bool) × NFPay K} {a b : (ℕ × Bool) × ℕ}
    (h : NFConn ws listOne tsrc word x a b) : a ∈ fuseRowSlots word x.1 := by
  obtain ⟨j, -, hj, -, -⟩ := h
  exact List.mem_of_getElem? hj

/-- The right end of a connection is a slot of the node. -/
theorem NFConn.mem_right {x : List (ℕ × Bool) × NFPay K} {a b : (ℕ × Bool) × ℕ}
    (h : NFConn ws listOne tsrc word x a b) : b ∈ fuseRowSlots word x.1 := by
  obtain ⟨-, j', -, hj', -⟩ := h
  exact List.mem_of_getElem? hj'

end NFConnFacts

/-! ## The joins through the disk -/

section Elim

variable {K : Type} (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (word : ℕ → Word)

/-- **Two slots joined at the start or across an eliminated ribbon** (Section 14): joined by a node at the start of the
elimination, or a letter of an internal ribbon `e ∉ Rs` read at its two ends. -/
def ElimJoin (nodes₀ : List (List (ℕ × Bool) × NFPay K)) (IO Rs : List ℕ) (a b : (ℕ × Bool) × ℕ) : Prop :=
  (∃ x ∈ nodes₀, NFConn ws listOne tsrc word x a b) ∨ ∃ e ∈ IO, e ∉ Rs ∧ RibbonEdge word e a b

/-- **Every node joins the slots of its row joined through the disk**, and no slot of its row is joined through the
disk to a slot of another node (Section 14). -/
def ElimJoins (nodes₀ : List (List (ℕ × Bool) × NFPay K)) (IO : List ℕ) (nodes : List (List (ℕ × Bool) × NFPay K))
    (Rs : List ℕ) : Prop :=
  ∀ w ∈ nodes, ∀ a ∈ fuseRowSlots word w.1, ∀ b ∈ fuseRowSlots word (nodes.flatMap Prod.fst),
    Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b →
      b ∈ fuseRowSlots word w.1 ∧ NFConn ws listOne tsrc word w a b

variable {ws listOne tsrc word}

/-- **The nodes at the start join the slots joined through the disk**: before any elimination the joins through the
disk are those of the nodes, each inside one node. -/
theorem elimJoins_start {nodes₀ : List (List (ℕ × Bool) × NFPay K)} (nd : (nodes₀.flatMap Prod.fst).Nodup)
    (IO : List ℕ) : ElimJoins ws listOne tsrc word nodes₀ IO nodes₀ IO := by
  have rownd : ∀ w ∈ nodes₀, (fuseRowSlots word w.1).Nodup := fun w hw =>
    nodup_fuseRowSlots word (nodup_of_mem_flatMap nd hw)
  have same : ∀ x ∈ nodes₀, ∀ w ∈ nodes₀, ∀ {a : (ℕ × Bool) × ℕ}, a ∈ fuseRowSlots word x.1 →
      a ∈ fuseRowSlots word w.1 → x = w := fun x hx w hw a hax haw =>
    eq_of_mem_flatMap_of_nodup nd hx hw (mem_fuseRowSlots.mp hax).1 (mem_fuseRowSlots.mp haw).1
  have key : ∀ a b, Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO IO) a b →
      ∀ w ∈ nodes₀, (a ∈ fuseRowSlots word w.1 ↔ b ∈ fuseRowSlots word w.1) ∧
        (a ∈ fuseRowSlots word w.1 → NFConn ws listOne tsrc word w a b) := by
    intro a b h
    induction h with
    | rel a b hab =>
        rcases hab with ⟨x, hx, hc⟩ | ⟨e, he, hn, -⟩
        · intro w hw
          refine ⟨⟨fun ha => ?_, fun hb => ?_⟩, fun ha => ?_⟩
          · obtain rfl := same x hx w hw hc.mem_left ha
            exact hc.mem_right
          · obtain rfl := same x hx w hw hc.mem_right hb
            exact hc.mem_left
          · obtain rfl := same x hx w hw hc.mem_left ha
            exact hc
        · exact absurd he hn
    | refl a => exact fun w _ => ⟨Iff.rfl, fun ha => NFConn.refl ha⟩
    | symm a b _ ih =>
        exact fun w hw => ⟨(ih w hw).1.symm, fun hb => ((ih w hw).2 ((ih w hw).1.mpr hb)).symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
        exact fun w hw => ⟨(ih₁ w hw).1.trans (ih₂ w hw).1, fun ha => NFConn.trans (rownd w hw)
          ((ih₁ w hw).2 ha) ((ih₂ w hw).2 ((ih₁ w hw).1.mp ha))⟩
  intro w hw a ha b _ h
  exact ⟨(key a b h w hw).1.mp ha, (key a b h w hw).2 ha⟩

end Elim

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **Every node of the state of a fusion represents a function in the normal form.** -/
theorem FuseNet.rep {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) {x : List (ℕ × Bool) × NFPay K}
    (hx : x ∈ nodes) : ∃ V, T.NFRep X ws pa word S x.1 x.2 V := by
  obtain ⟨A, hA, repA, -⟩ := h.value
  subst hA
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact ⟨a.2.2, (repA a ha).1⟩

/-- The ports of every node of a fusion network are crossing ribbons. -/
theorem FuseNet.row_es {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) {x : List (ℕ × Bool) × NFPay K}
    (hx : x ∈ nodes) : ∀ q ∈ x.1, q.1 ∈ es := fun q hq => h.inEs q (List.mem_flatMap.mpr ⟨x, hx, hq⟩)

/-- **A letter of a ribbon read at its two ends lies in the slots of the two ends.** -/
theorem ribbonEdge_slots {p : ℕ × Bool} {a b : (ℕ × Bool) × ℕ} (h : RibbonEdge word p.1 a b) :
    (a.1 = p ∧ b.1 = Direct.mate p ∨ a.1 = Direct.mate p ∧ b.1 = p) ∧ a.2 < (word a.1.1).length ∧
      b.2 < (word b.1.1).length := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, by rw [h₁]; exact h₄, by rw [h₂]; omega⟩
  obtain ⟨⟨ea, ba⟩, ka⟩ := a
  obtain ⟨⟨eb, bb⟩, kb⟩ := b
  obtain ⟨e, bp⟩ := p
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  cases ba <;> cases bp <;> simp [Direct.mate]

/-- **A fusion keeps the joins through the disk** (Section 14): a chain through the fused ribbon alternates between
chains of the old joins inside the two nodes and letters of the ribbon, which the fused node joins. -/
theorem elimJoins_fuse {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    {rest : List (List (ℕ × Bool) × NFPay K)} (hs : fuseSplit nodes = some (p, x, y, rest)) :
    ElimJoins ws listOne tsrc word nodes₀ IO (X.fuseNF F ws pa p x y :: rest) (Rs.erase p.1) := by
  obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hs
  have h1 := List.Perm.flatMap_right Prod.fst perm
  simp only [List.flatMap_cons] at h1
  have nd3 : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := h1.nodup_iff.mp h.nodup_ports
  have ndx : x.1.Nodup := (List.nodup_append.mp nd3).1
  have ndy : y.1.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd3).2.1).1
  have dxy : ∀ q ∈ x.1, q ∉ y.1 := fun q hq hq' =>
    (List.nodup_append.mp nd3).2.2 q hq q (List.mem_append_left _ hq') rfl
  have dxr : ∀ q ∈ x.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp nd3).2.2 q hq q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, hq'⟩)) rfl
  have dyr : ∀ q ∈ y.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp (List.nodup_append.mp nd3).2.1).2.2 q hq q (List.mem_flatMap.mpr ⟨w, hw, hq'⟩) rfl
  have inX : x ∈ nodes := perm.symm.subset List.mem_cons_self
  have inY : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have inR : ∀ w ∈ rest, w ∈ nodes := fun w hw =>
    perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  have curOf : ∀ {w b}, w ∈ nodes → b ∈ fuseRowSlots word w.1 → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) :=
    fun hw hb => mem_fuseRowSlots_flatMap.mpr ⟨_, hw, hb⟩
  obtain ⟨Vx, rx⟩ := h.rep inX
  obtain ⟨Vy, ry⟩ := h.rep inY
  -- the ports of the fused node
  have zSub : ∀ r ∈ (X.fuseNF F ws pa p x y).1, r ∈ x.1 ∨ r ∈ y.1 := by
    intro r hr
    rw [FoldedExtraction.fuseNF_fst hp hq] at hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | (hr | hr)
    · exact Or.inr (List.mem_of_mem_drop hr)
    · exact Or.inr (List.mem_of_mem_take hr)
    · exact Or.inl (List.mem_of_mem_drop hr)
    · exact Or.inl (List.mem_of_mem_take hr)
  let C : (ℕ × Bool) × ℕ → Prop := fun a => a ∈ fuseRowSlots word x.1 ∨ a ∈ fuseRowSlots word y.1
  let E3 : (ℕ × Bool) × ℕ → (ℕ × Bool) × ℕ → Prop := fun c d =>
    NFConn ws listOne tsrc word x c d ∨ NFConn ws listOne tsrc word y c d ∨ RibbonEdge word p.1 c d
  have curC : ∀ {b}, C b → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) := by
    rintro b (hb | hb)
    · exact curOf inX hb
    · exact curOf inY hb
  have hKO : ∀ a b, C a → C b → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b →
      Relation.EqvGen E3 a b := by
    rintro a b (ha | ha) hb hab
    · exact Relation.EqvGen.rel _ _ (Or.inl (hJ x inX a ha b (curC hb) hab).2)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (hJ y inY a ha b (curC hb) hab).2))
  have hE : ∀ a b, RibbonEdge word p.1 a b → C a ∧ C b ∧ Relation.EqvGen E3 a b := by
    intro a b he
    obtain ⟨hends, hla, hlb⟩ := ribbonEdge_slots he
    refine ⟨?_, ?_, Relation.EqvGen.rel _ _ (Or.inr (Or.inr he))⟩
    · rcases hends with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨e1 ▸ hp, hla⟩)
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨e1 ▸ hq, hla⟩)
    · rcases hends with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨e2 ▸ hq, hlb⟩)
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨e2 ▸ hp, hlb⟩)
  have hR' : ∀ c d, ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1) c d →
      ElimJoin ws listOne tsrc word nodes₀ IO Rs c d ∨ RibbonEdge word p.1 c d := by
    rintro c d (hc | ⟨e, he, hn, hr⟩)
    · exact Or.inl (Or.inl hc)
    · by_cases hep : e = p.1
      · subst hep
        exact Or.inr hr
      · exact Or.inl (Or.inr ⟨e, he, fun hm => hn ((List.mem_erase_of_ne hep).mpr hm), hr⟩)
  intro w hw a ha b hb hab
  have M := eqvGen_merge (Q := Relation.EqvGen E3) (C := C) hR' (fun a b h => Relation.EqvGen.symm a b h)
    (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂) hKO hE hab
  -- a slot of the new state is a slot of the state
  have curNew : ∀ {b}, b ∈ fuseRowSlots word ((X.fuseNF F ws pa p x y :: rest).flatMap Prod.fst) →
      (C b ∧ b ∈ fuseRowSlots word (X.fuseNF F ws pa p x y).1) ∨ ∃ w' ∈ rest, b ∈ fuseRowSlots word w'.1 := by
    intro b hb
    obtain ⟨w', hw', hbw'⟩ := mem_fuseRowSlots_flatMap.mp hb
    rcases List.mem_cons.mp hw' with rfl | hw'
    · refine Or.inl ⟨?_, hbw'⟩
      obtain ⟨hb1, hb2⟩ := mem_fuseRowSlots.mp hbw'
      rcases zSub _ hb1 with h' | h'
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨h', hb2⟩)
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨h', hb2⟩)
    · exact Or.inr ⟨w', hw', hbw'⟩
  -- a slot of a node of the rest is no slot of the two nodes
  have offC : ∀ {w' c}, w' ∈ rest → c ∈ fuseRowSlots word w'.1 → ¬ C c := by
    rintro w' c hw' hc (hc' | hc')
    · exact dxr _ (mem_fuseRowSlots.mp hc').1 w' hw' (mem_fuseRowSlots.mp hc).1
    · exact dyr _ (mem_fuseRowSlots.mp hc').1 w' hw' (mem_fuseRowSlots.mp hc).1
  rcases List.mem_cons.mp hw with rfl | hw
  · -- the fused node
    have hCa : C a := by
      obtain ⟨ha1, ha2⟩ := mem_fuseRowSlots.mp ha
      rcases zSub _ ha1 with h' | h'
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨h', ha2⟩)
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨h', ha2⟩)
    obtain ⟨b', hb', hbb'⟩ := M.1.mp ⟨a, hCa, Relation.EqvGen.refl _⟩
    rcases curNew hb with ⟨hCb, hbz⟩ | ⟨w', hw', hbw'⟩
    · refine ⟨hbz, X.nfConn_fuseNF listOne tsrc fits pf htr hp hq (h.row_es inX) (h.row_es inY)
        (List.nodup_append.mpr ⟨ndy, ndx, fun c hc d hd e => dxy d hd (e ▸ hc)⟩) rx ry ha hbz ?_⟩
      exact M.2.1 a b hCa hCb (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
    · exact absurd hb' (offC hw' (hJ w' (inR w' hw') b hbw' b' (curC hb') hbb').1)
  · -- a node of the rest
    have hnC : ¬ ∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a' := by
      rintro ⟨a', ha', haa'⟩
      exact offC hw (hJ w (inR w hw) a ha a' (curC ha') haa').1 ha'
    have hbOld : b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) := by
      rcases curNew hb with ⟨hCb, -⟩ | ⟨w', hw', hbw'⟩
      · exact curC hCb
      · exact curOf (inR w' hw') hbw'
    exact hJ w (inR w hw) a ha b hbOld (M.2.2 hnC)

/-- **A cap keeps the joins through the disk** (Section 14): a chain through the capped ribbon alternates between chains
of the old joins inside the node and letters of the ribbon, which the capped node joins. -/
theorem elimJoins_cap {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs) {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K}
    {rest : List (List (ℕ × Bool) × NFPay K)} (hs : capSplit nodes = some (p, x, rest)) :
    ElimJoins ws listOne tsrc word nodes₀ IO (X.capLoopNF F ws pa p x :: rest) (Rs.erase p.1) := by
  obtain ⟨perm, hp, adj⟩ := capSplit_spec hs
  obtain ⟨R, hR⟩ := rotate_of_adjacentIn hp adj
  have h1 := List.Perm.flatMap_right Prod.fst perm
  simp only [List.flatMap_cons] at h1
  have nd2 : (x.1 ++ rest.flatMap Prod.fst).Nodup := h1.nodup_iff.mp h.nodup_ports
  have ndx : x.1.Nodup := (List.nodup_append.mp nd2).1
  have dxr : ∀ q ∈ x.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp nd2).2.2 q hq q (List.mem_flatMap.mpr ⟨w, hw, hq'⟩) rfl
  have inX : x ∈ nodes := perm.symm.subset List.mem_cons_self
  have inR : ∀ w ∈ rest, w ∈ nodes := fun w hw => perm.symm.subset (List.mem_cons_of_mem _ hw)
  have curOf : ∀ {w b}, w ∈ nodes → b ∈ fuseRowSlots word w.1 → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) :=
    fun hw hb => mem_fuseRowSlots_flatMap.mpr ⟨_, hw, hb⟩
  obtain ⟨Vx, rx⟩ := h.rep inX
  have hq : Direct.mate p ∈ x.1 := (List.rotate_perm x.1 (x.1.idxOf p)).subset (by rw [hR]; simp)
  have fst : (X.capLoopNF F ws pa p x).1 = R := by
    simp [FoldedExtraction.capLoopNF, FoldedExtraction.rotKNF_fst, hR]
  have zSub : ∀ r ∈ (X.capLoopNF F ws pa p x).1, r ∈ x.1 := by
    intro r hr
    rw [fst] at hr
    exact (List.rotate_perm x.1 (x.1.idxOf p)).subset (by rw [hR]; simp [hr])
  let C : (ℕ × Bool) × ℕ → Prop := fun a => a ∈ fuseRowSlots word x.1
  let E2 : (ℕ × Bool) × ℕ → (ℕ × Bool) × ℕ → Prop := fun c d =>
    NFConn ws listOne tsrc word x c d ∨ RibbonEdge word p.1 c d
  have hKO : ∀ a b, C a → C b → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b →
      Relation.EqvGen E2 a b := fun a b ha hb hab =>
    Relation.EqvGen.rel _ _ (Or.inl (hJ x inX a ha b (curOf inX hb) hab).2)
  have hE : ∀ a b, RibbonEdge word p.1 a b → C a ∧ C b ∧ Relation.EqvGen E2 a b := by
    intro a b he
    obtain ⟨hends, hla, hlb⟩ := ribbonEdge_slots he
    refine ⟨?_, ?_, Relation.EqvGen.rel _ _ (Or.inr he)⟩
    · rcases hends with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact mem_fuseRowSlots.mpr ⟨e1 ▸ hp, hla⟩
      · exact mem_fuseRowSlots.mpr ⟨e1 ▸ hq, hla⟩
    · rcases hends with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact mem_fuseRowSlots.mpr ⟨e2 ▸ hq, hlb⟩
      · exact mem_fuseRowSlots.mpr ⟨e2 ▸ hp, hlb⟩
  have hR' : ∀ c d, ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1) c d →
      ElimJoin ws listOne tsrc word nodes₀ IO Rs c d ∨ RibbonEdge word p.1 c d := by
    rintro c d (hc | ⟨e, he, hn, hr⟩)
    · exact Or.inl (Or.inl hc)
    · by_cases hep : e = p.1
      · subst hep
        exact Or.inr hr
      · exact Or.inl (Or.inr ⟨e, he, fun hm => hn ((List.mem_erase_of_ne hep).mpr hm), hr⟩)
  intro w hw a ha b hb hab
  have M := eqvGen_merge (Q := Relation.EqvGen E2) (C := C) hR' (fun a b h => Relation.EqvGen.symm a b h)
    (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂) hKO hE hab
  have curNew : ∀ {b}, b ∈ fuseRowSlots word ((X.capLoopNF F ws pa p x :: rest).flatMap Prod.fst) →
      (C b ∧ b ∈ fuseRowSlots word (X.capLoopNF F ws pa p x).1) ∨ ∃ w' ∈ rest, b ∈ fuseRowSlots word w'.1 := by
    intro b hb
    obtain ⟨w', hw', hbw'⟩ := mem_fuseRowSlots_flatMap.mp hb
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨hb1, hb2⟩ := mem_fuseRowSlots.mp hbw'
      exact Or.inl ⟨mem_fuseRowSlots.mpr ⟨zSub _ hb1, hb2⟩, hbw'⟩
    · exact Or.inr ⟨w', hw', hbw'⟩
  have offC : ∀ {w' c}, w' ∈ rest → c ∈ fuseRowSlots word w'.1 → ¬ C c := fun hw' hc hc' =>
    dxr _ (mem_fuseRowSlots.mp hc').1 _ hw' (mem_fuseRowSlots.mp hc).1
  rcases List.mem_cons.mp hw with rfl | hw
  · have hCa : C a := by
      obtain ⟨ha1, ha2⟩ := mem_fuseRowSlots.mp ha
      exact mem_fuseRowSlots.mpr ⟨zSub _ ha1, ha2⟩
    obtain ⟨b', hb', hbb'⟩ := M.1.mp ⟨a, hCa, Relation.EqvGen.refl _⟩
    rcases curNew hb with ⟨hCb, hbz⟩ | ⟨w', hw', hbw'⟩
    · exact ⟨hbz, X.nfConn_capLoopNF listOne tsrc fits pf htr hR (h.row_es inX) ndx rx ha hbz
        (M.2.1 a b hCa hCb (Relation.EqvGen.refl _) (Relation.EqvGen.refl _))⟩
    · exact absurd hb' (offC hw' (hJ w' (inR w' hw') b hbw' b' (curOf inX hb') hbb').1)
  · have hnC : ¬ ∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a' := by
      rintro ⟨a', ha', haa'⟩
      exact offC hw (hJ w (inR w hw) a ha a' (curOf inX ha') haa').1 ha'
    have hbOld : b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) := by
      rcases curNew hb with ⟨hCb, -⟩ | ⟨w', hw', hbw'⟩
      · exact curOf inX hCb
      · exact curOf (inR w' hw') hbw'
    exact hJ w (inR w hw) a ha b hbOld (M.2.2 hnC)

/-- **One step of the elimination keeps the joins through the disk.** -/
theorem elimJoins_step {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs) :
    ∃ Rs', T.FuseNet X ws pa word S es (X.elimStepNF F ws pa nodes) Rs' Bd Z ∧
      ElimJoins ws listOne tsrc word nodes₀ IO (X.elimStepNF F ws pa nodes) Rs' := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    exact ⟨_, h.fuse fits pf hf, elimJoins_fuse fits pf htr h hJ hf⟩
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      exact ⟨_, h.cap fits pf hc, elimJoins_cap fits pf htr h hJ hc⟩
    | none => exact ⟨Rs, h, hJ⟩

/-- **The elimination keeps the joins through the disk**, for any number of steps. -/
theorem elimJoins_eliminate {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {nodes₀ : List (List (ℕ × Bool) × NFPay K)} {IO : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ),
      T.FuseNet X ws pa word S es nodes Rs Bd Z → ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs →
        ∃ Rs', T.FuseNet X ws pa word S es (X.eliminateNF F ws pa k nodes) Rs' Bd Z ∧
          ElimJoins ws listOne tsrc word nodes₀ IO (X.eliminateNF F ws pa k nodes) Rs'
  | 0, _, Rs, h, hJ => ⟨Rs, h, hJ⟩
  | k + 1, _, _, h, hJ => by
    obtain ⟨Rs', h', hJ'⟩ := elimJoins_step fits pf htr h hJ
    exact elimJoins_eliminate fits pf htr k _ Rs' h' hJ'

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  {word : ℕ → Word} {cross : List ℕ} {es : List ℕ}

/-- **The juxtaposition of nodes joins the slots each node joins.** -/
theorem nfConn_closeNF (pf : PortsFit ws cross pa word es) :
    ∀ (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, ∀ q ∈ x.1, q.1 ∈ es) →
      (∀ x ∈ nodes, x.2.map.tgt ws = (x.1.map pa).flatMap ws.word) →
      ∀ w ∈ nodes, ∀ {a b : (ℕ × Bool) × ℕ}, NFConn ws listOne tsrc word w a b →
        NFConn ws listOne tsrc word (X.closeNF F ws nodes) a b
  | [], _, _, w, hw, _, _, _ => absurd hw List.not_mem_nil
  | x :: xs, hes, htgt, w, hw, a, b, hc => by
    show NFConn ws listOne tsrc word (x.1 ++ (X.closeNF F ws xs).1, X.tensorPay F ws x.2 (X.closeNF F ws xs).2) a b
    rcases List.mem_cons.mp hw with rfl | hw
    · exact X.nfConn_tensorPay_left listOne tsrc hc
    · exact X.nfConn_tensorPay_right listOne tsrc pf (hes x List.mem_cons_self) (htgt x List.mem_cons_self)
        (nfConn_closeNF pf xs (fun y hy => hes y (List.mem_cons_of_mem _ hy))
          (fun y hy => htgt y (List.mem_cons_of_mem _ hy)) w hw hc)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
