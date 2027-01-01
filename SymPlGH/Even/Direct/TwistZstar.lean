module

public import SymPlGH.Even.Direct.RecordDomain

/-!
# The record domain `Z_*` with lists on the global slots

Lemmas 14.35 and 14.36, read at the lifts
(Lemmas 13.25, 13.27 and 13.28): a list of a twisted node is the permutation `α_g A_t` of the global slots,
which carries the slots of a sort to the slots of another sort; every permitted list of one occurrence moves the
sorts in the same way (its twist is fixed by the diagram), and a position computed from a start by successive lists
or inverse lists is a homomorphism on `Z`.

* `SlotFrame.Slot`, `SlotFrame.label`: the global slots of a slot frame and their labels.
* `TwistLayout`: the layout of the record with the list of every occurrence a permutation of the global slots, all its
  permitted lists moving the codes by one permutation (`codeMap`), and its `Reads`, `Zstar`.
* `TwistOperation`, `TwistOperation.Commutes`, `TwistOperation.commuting`: a Mal'tsev operation keeping the labels of
  every code; four lists commute when they move the codes by one permutation and the fourth carries the combination
  of three slots of one code to the combination of their images; with labels injective on the global slots these
  quadruples form a subgroup.
* `TwistOperation.Closed`, `TwistLayout.zstar_preserved`: **(Lemma 14.35) with Lemma 14.36 in the labelled frame**: an
  operation under which the permitted lists combine slot by slot, and the combination commutes, preserves `Z_*`.
* `TwistLayout.Positions`, `TwistLayout.pullback_preserved`: a preserved relation on the labels of finitely many
  positions, pulled back to `Z_*`, is preserved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

variable {d : ℕ}

/-- The global slots of a slot frame: a code and a position of it. -/
abbrev SlotFrame.Slot (σ : SlotFrame d) := Σ c : Fin σ.codes, Fin (σ.size c)

/-- The label of a global slot. -/
def SlotFrame.label (σ : SlotFrame d) (x : σ.Slot) : Fin d := σ.embed x.1 x.2

/-- **The layout of the record in the labelled frame** (Lemmas 13.28 and 14.36): as `RecordLayout`, with the list
of every occurrence a permutation of the global slots (one variable for the image of every slot), all its permitted
lists moving the codes by one permutation, the start of every strand a position of its code, the group words in the
leaf lists, the root list and the circle returns. -/
structure TwistLayout (σ : SlotFrame d) (n : ℕ) where
  occurrences : ℕ
  slot : Fin occurrences → σ.Slot → Fin n
  allowed : Fin occurrences → Set (Equiv.Perm σ.Slot)
  codeMap : Fin occurrences → Equiv.Perm (Fin σ.codes)
  allowed_code : ∀ f, ∀ l ∈ allowed f, ∀ x, (l x).1 = codeMap f x.1
  starts : ℕ
  code : Fin starts → Fin σ.codes
  start : Fin starts → Fin n
  words : List GroupWordNode
  root : ℕ
  circles : List (ℕ × Fin starts)

namespace TwistLayout

variable {σ : SlotFrame d} {n : ℕ} (L : TwistLayout σ n)

/-- The leaf lists of the word program from the lists of the occurrences. -/
def leafOf (lists : Fin L.occurrences → Equiv.Perm σ.Slot) (f : ℕ) : Equiv.Perm σ.Slot :=
  if h : f < L.occurrences then lists ⟨f, h⟩ else 1

/-- The assignment `z` reads the lists `lists` at the occurrences and the positions `pos` at the starts, every list
permitted (`z ∈ Z` of Lemma 13.28). -/
structure Reads (z : Fin n → Fin d) (lists : Fin L.occurrences → Equiv.Perm σ.Slot)
    (pos : (s : Fin L.starts) → Fin (σ.size (L.code s))) : Prop where
  allowed : ∀ f, lists f ∈ L.allowed f
  slots : ∀ f x, z (L.slot f x) = σ.label (lists f x)
  starts : ∀ s, z (L.start s) = σ.embed (L.code s) (pos s)

/-- **The domain `Z_*` of the labelled frame**: the assignments of `Z` at which the list of the root is the identity
and every circle returns to the position of its cut. -/
def Zstar (z : Fin n → Fin d) : Prop :=
  ∃ lists pos, L.Reads z lists pos ∧ groupWordValue L.words (L.leafOf lists) L.root = 1 ∧
    ∀ circle ∈ L.circles, groupWordValue L.words (L.leafOf lists) circle.1 ⟨L.code circle.2, pos circle.2⟩ =
      ⟨L.code circle.2, pos circle.2⟩

variable {L}

/-- **The decoding of a point of `Z` is unique** when the labels of the global slots are distinct. -/
theorem Reads.unique (hinj : Function.Injective σ.label) {z : Fin n → Fin d}
    {lists lists' : Fin L.occurrences → Equiv.Perm σ.Slot}
    {pos pos' : (s : Fin L.starts) → Fin (σ.size (L.code s))}
    (first : L.Reads z lists pos) (second : L.Reads z lists' pos') : lists = lists' ∧ pos = pos' := by
  refine ⟨funext fun f => Equiv.ext fun x => hinj ((first.slots f x).symm.trans (second.slots f x)),
    funext fun s => σ.embed_injective _ ((first.starts s).symm.trans (second.starts s))⟩

end TwistLayout

/-- **A slot operation of the labelled frame**: a Mal'tsev operation on the labels keeping the positions of every
code (one operation for every global sort, Section 12, read on the labels of the codes). -/
structure TwistOperation (σ : SlotFrame d) (operation : Fin d → Fin d → Fin d → Fin d) : Prop where
  malTsev : IsMalTsev operation
  range : ∀ c (i j k : Fin (σ.size c)), ∃ l, σ.embed c l = operation (σ.embed c i) (σ.embed c j) (σ.embed c k)

namespace TwistOperation

variable {σ : SlotFrame d} {n : ℕ} {operation : Fin d → Fin d → Fin d → Fin d} (hop : TwistOperation σ operation)

/-- The operation on the positions of one code. -/
def onCode (c : Fin σ.codes) (i j k : Fin (σ.size c)) : Fin (σ.size c) :=
  Classical.choose (hop.range c i j k)

/-- The embedding takes the operation on codes to the operation. -/
theorem embed_onCode (c : Fin σ.codes) (i j k : Fin (σ.size c)) :
    σ.embed c (hop.onCode c i j k) = operation (σ.embed c i) (σ.embed c j) (σ.embed c k) :=
  Classical.choose_spec (hop.range c i j k)

/-- **Four lists commute with the operation** (Lemma 13.28 and Section 12): they move the codes by one permutation, and
the
fourth carries the combination of three slots of one code to the combination of their images under the first three. -/
def Commutes (_hop : TwistOperation σ operation)
    (Q : Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot) : Prop :=
  ∃ κ : Equiv.Perm (Fin σ.codes), (∀ x, (Q.1 x).1 = κ x.1) ∧ (∀ x, (Q.2.1 x).1 = κ x.1) ∧
    (∀ x, (Q.2.2.1 x).1 = κ x.1) ∧ (∀ x, (Q.2.2.2 x).1 = κ x.1) ∧
    ∀ x₁ x₂ x₃ x : σ.Slot, x₁.1 = x.1 → x₂.1 = x.1 → x₃.1 = x.1 →
      σ.label x = operation (σ.label x₁) (σ.label x₂) (σ.label x₃) →
      σ.label (Q.2.2.2 x) = operation (σ.label (Q.1 x₁)) (σ.label (Q.2.1 x₂)) (σ.label (Q.2.2.1 x₃))

include hop in
/-- The combination of three slots of one code is a slot of that code. -/
theorem exists_combination (x₁ x₂ x₃ : σ.Slot) (h₂ : x₂.1 = x₁.1) (h₃ : x₃.1 = x₁.1) :
    ∃ y : σ.Slot, y.1 = x₁.1 ∧ σ.label y = operation (σ.label x₁) (σ.label x₂) (σ.label x₃) := by
  obtain ⟨c₁, i₁⟩ := x₁
  obtain ⟨c₂, i₂⟩ := x₂
  obtain ⟨c₃, i₃⟩ := x₃
  simp only at h₂ h₃
  subst h₂ h₃
  exact ⟨⟨_, hop.onCode _ i₁ i₂ i₃⟩, rfl, hop.embed_onCode _ i₁ i₂ i₃⟩

/-- **The commuting quadruples form a subgroup** (Lemma 13.28: every element of the subgroup generated on the
disjoint union by the permitted lists commutes with the operation, by substitution), when the labels of the global
slots are distinct. -/
def commuting (hinj : Function.Injective σ.label) :
    Subgroup (Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot) where
  carrier := {Q | hop.Commutes Q}
  one_mem' := ⟨1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ h => h⟩
  mul_mem' := by
    rintro ⟨a₁, a₂, a₃, a⟩ ⟨b₁, b₂, b₃, b⟩ ⟨κa, ha₁, ha₂, ha₃, ha, hla⟩ ⟨κb, hb₁, hb₂, hb₃, hb, hlb⟩
    refine ⟨κa * κb, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x₁ x₂ x₃ x e₁ e₂ e₃ hx => ?_⟩
    · change (a₁ (b₁ x)).1 = κa (κb x.1)
      rw [ha₁, hb₁]
    · change (a₂ (b₂ x)).1 = κa (κb x.1)
      rw [ha₂, hb₂]
    · change (a₃ (b₃ x)).1 = κa (κb x.1)
      rw [ha₃, hb₃]
    · change (a (b x)).1 = κa (κb x.1)
      rw [ha, hb]
    · change σ.label (a (b x)) = operation (σ.label (a₁ (b₁ x₁))) (σ.label (a₂ (b₂ x₂))) (σ.label (a₃ (b₃ x₃)))
      have hbx := hlb x₁ x₂ x₃ x e₁ e₂ e₃ hx
      refine hla (b₁ x₁) (b₂ x₂) (b₃ x₃) (b x) ?_ ?_ ?_ hbx
      · rw [hb₁, hb, e₁]
      · rw [hb₂, hb, e₂]
      · rw [hb₃, hb, e₃]
  inv_mem' := by
    rintro ⟨a₁, a₂, a₃, a⟩ ⟨κa, ha₁, ha₂, ha₃, ha, hla⟩
    have back : ∀ (e : Equiv.Perm σ.Slot), (∀ x, (e x).1 = κa x.1) → ∀ x, (e⁻¹ x).1 = κa⁻¹ x.1 := by
      intro e he x
      have h := he (e⁻¹ x)
      have hx : e (e⁻¹ x) = x := by simp
      rw [hx] at h
      rw [h]
      simp
    refine ⟨κa⁻¹, back a₁ ha₁, back a₂ ha₂, back a₃ ha₃, back a ha, fun x₁ x₂ x₃ x e₁ e₂ e₃ hx => ?_⟩
    change σ.label (a⁻¹ x) = operation (σ.label (a₁⁻¹ x₁)) (σ.label (a₂⁻¹ x₂)) (σ.label (a₃⁻¹ x₃))
    obtain ⟨y, hy, hly⟩ := hop.exists_combination (a₁⁻¹ x₁) (a₂⁻¹ x₂) (a₃⁻¹ x₃)
      (by rw [back a₂ ha₂, back a₁ ha₁, e₁, e₂]) (by rw [back a₃ ha₃, back a₁ ha₁, e₁, e₃])
    have hay := hla (a₁⁻¹ x₁) (a₂⁻¹ x₂) (a₃⁻¹ x₃) y hy.symm (by rw [hy, back a₂ ha₂, back a₁ ha₁, e₁, e₂])
      (by rw [hy, back a₃ ha₃, back a₁ ha₁, e₁, e₃]) hly
    have s₁ : a₁ (a₁⁻¹ x₁) = x₁ := by simp
    have s₂ : a₂ (a₂⁻¹ x₂) = x₂ := by simp
    have s₃ : a₃ (a₃⁻¹ x₃) = x₃ := by simp
    change σ.label (a y) = operation (σ.label (a₁ (a₁⁻¹ x₁))) (σ.label (a₂ (a₂⁻¹ x₂))) (σ.label (a₃ (a₃⁻¹ x₃))) at hay
    rw [s₁, s₂, s₃] at hay
    have hyx : a y = x := hinj (hay.trans hx.symm)
    have hay' : a⁻¹ (a y) = y := by simp
    rw [← hyx, hay']
    exact hly

/-- **The conditions of the native tests of the permitted lists on a layout**: the permitted lists of every
occurrence combine slot by slot into a permitted list, and four permitted lists of which the fourth is the combination
of the first three carry the combination of three slots of one code to the combination of their images. -/
structure Closed (_hop : TwistOperation σ operation) (L : TwistLayout σ n) : Prop where
  allowed : ∀ f (L₁ L₂ L₃ : Equiv.Perm σ.Slot), L₁ ∈ L.allowed f → L₂ ∈ L.allowed f → L₃ ∈ L.allowed f →
    ∃ L₄ ∈ L.allowed f, ∀ x, σ.label (L₄ x) = operation (σ.label (L₁ x)) (σ.label (L₂ x)) (σ.label (L₃ x))
  action : ∀ f (L₁ L₂ L₃ L₄ : Equiv.Perm σ.Slot), L₁ ∈ L.allowed f → L₂ ∈ L.allowed f → L₃ ∈ L.allowed f →
    L₄ ∈ L.allowed f → (∀ x, σ.label (L₄ x) = operation (σ.label (L₁ x)) (σ.label (L₂ x)) (σ.label (L₃ x))) →
    ∀ x₁ x₂ x₃ x : σ.Slot, x₁.1 = x.1 → x₂.1 = x.1 → x₃.1 = x.1 →
      σ.label x = operation (σ.label x₁) (σ.label x₂) (σ.label x₃) →
      σ.label (L₄ x) = operation (σ.label (L₁ x₁)) (σ.label (L₂ x₂)) (σ.label (L₃ x₃))

end TwistOperation

namespace TwistLayout

variable {σ : SlotFrame d} {n : ℕ} {L : TwistLayout σ n} {operation : Fin d → Fin d → Fin d → Fin d}

/-- The combination of three points, coordinatewise. -/
abbrev combineAt (operation : Fin d → Fin d → Fin d → Fin d) (z₁ z₂ z₃ : Fin n → Fin d) : Fin n → Fin d :=
  fun i => operation (z₁ i) (z₂ i) (z₃ i)

/-- The four leaf functions of a combination. -/
def quad (L : TwistLayout σ n) (l₁ l₂ l₃ l : Fin L.occurrences → Equiv.Perm σ.Slot) (f : ℕ) :
    Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot :=
  (L.leafOf l₁ f, L.leafOf l₂ f, L.leafOf l₃ f, L.leafOf l f)

/-- The group word value of a quadruple is the quadruple of the group word values. -/
theorem word_quad (L : TwistLayout σ n) (l₁ l₂ l₃ l : Fin L.occurrences → Equiv.Perm σ.Slot) (i : ℕ) :
    groupWordValue L.words (L.quad l₁ l₂ l₃ l) i =
      (groupWordValue L.words (L.leafOf l₁) i, groupWordValue L.words (L.leafOf l₂) i,
        groupWordValue L.words (L.leafOf l₃) i, groupWordValue L.words (L.leafOf l) i) := by
  have p1 := map_groupWordValue (MonoidHom.fst _ _) L.words (L.quad l₁ l₂ l₃ l) i
  have p2 := map_groupWordValue ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) L.words (L.quad l₁ l₂ l₃ l) i
  have p3 := map_groupWordValue ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
    L.words (L.quad l₁ l₂ l₃ l) i
  have p4 := map_groupWordValue ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
    L.words (L.quad l₁ l₂ l₃ l) i
  exact Prod.ext p1 (Prod.ext p2 (Prod.ext p3 p4))

variable (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

include hinj in
/-- **The decoding of the combination of three points of `Z`**: its lists combine slot by slot, its positions code by
code, and the lists of every occurrence commute. -/
theorem reads_combine (closed : hop.Closed L) {z₁ z₂ z₃ : Fin n → Fin d}
    {l₁ l₂ l₃ : Fin L.occurrences → Equiv.Perm σ.Slot} {p₁ p₂ p₃ : (s : Fin L.starts) → Fin (σ.size (L.code s))}
    (r₁ : L.Reads z₁ l₁ p₁) (r₂ : L.Reads z₂ l₂ p₂) (r₃ : L.Reads z₃ l₃ p₃) :
    ∃ l : Fin L.occurrences → Equiv.Perm σ.Slot,
      L.Reads (combineAt operation z₁ z₂ z₃) l (fun s => hop.onCode _ (p₁ s) (p₂ s) (p₃ s)) ∧
      ∀ f, (L.quad l₁ l₂ l₃ l f) ∈ hop.commuting hinj := by
  classical
  have comb := fun f => closed.allowed f (l₁ f) (l₂ f) (l₃ f) (r₁.allowed f) (r₂.allowed f) (r₃.allowed f)
  let l : Fin L.occurrences → Equiv.Perm σ.Slot := fun f => Classical.choose (comb f)
  have lAllowed : ∀ f, l f ∈ L.allowed f := fun f => (Classical.choose_spec (comb f)).1
  have lRead : ∀ f x, σ.label (l f x) = operation (σ.label (l₁ f x)) (σ.label (l₂ f x)) (σ.label (l₃ f x)) :=
    fun f => (Classical.choose_spec (comb f)).2
  refine ⟨l, ⟨lAllowed, fun f x => ?_, fun s => ?_⟩, fun f => ?_⟩
  · change operation (z₁ (L.slot f x)) (z₂ (L.slot f x)) (z₃ (L.slot f x)) = _
    rw [r₁.slots, r₂.slots, r₃.slots, lRead]
  · change operation (z₁ (L.start s)) (z₂ (L.start s)) (z₃ (L.start s)) = _
    rw [r₁.starts, r₂.starts, r₃.starts, hop.embed_onCode]
  · unfold quad leafOf
    split_ifs with h
    · refine ⟨L.codeMap ⟨f, h⟩, L.allowed_code _ _ (r₁.allowed _), L.allowed_code _ _ (r₂.allowed _),
        L.allowed_code _ _ (r₃.allowed _), L.allowed_code _ _ (lAllowed _), ?_⟩
      exact closed.action ⟨f, h⟩ _ _ _ _ (r₁.allowed _) (r₂.allowed _) (r₃.allowed _) (lAllowed _) (lRead _)
    · exact (hop.commuting hinj).one_mem

include hinj in
/-- **The values of the nodes commute** (Lemma 13.28: a position computed from a start by lists and inverse lists is
a homomorphism on `Z`). -/
theorem words_commute {l₁ l₂ l₃ l : Fin L.occurrences → Equiv.Perm σ.Slot}
    (h : ∀ f, L.quad l₁ l₂ l₃ l f ∈ hop.commuting hinj) (w : ℕ) :
    hop.Commutes (groupWordValue L.words (L.leafOf l₁) w, groupWordValue L.words (L.leafOf l₂) w,
      groupWordValue L.words (L.leafOf l₃) w, groupWordValue L.words (L.leafOf l) w) := by
  have mem := groupWordValue_mem (hop.commuting hinj) L.words (L.quad l₁ l₂ l₃ l) h w
  rw [word_quad] at mem
  exact mem

include hinj in
/-- A list commuting with three copies of the identity fixes the slots of every code. -/
theorem eq_one_of_commutes {W : Equiv.Perm σ.Slot} (h : hop.Commutes (1, 1, 1, W)) : W = 1 := by
  obtain ⟨_, _, _, _, _, hl⟩ := h
  refine Equiv.ext fun x => hinj ?_
  have hx : σ.label x = operation (σ.label x) (σ.label x) (σ.label x) := (hop.malTsev.1 _ _).symm
  have := hl x x x x rfl rfl rfl hx
  change σ.label (W x) = operation (σ.label x) (σ.label x) (σ.label x) at this
  rw [this, ← hx]
  rfl

include hinj in
/-- **(Lemmas 14.35 and 14.36) in the labelled frame**: an operation under which the permitted lists combine and
commute preserves `Z_*`: the root list and the circle returns are kept, constants being fixed by idempotence. -/
theorem zstar_preserved (closed : hop.Closed L) : PreservesRelation operation L.Zstar := by
  rintro z₁ z₂ z₃ ⟨l₁, p₁, r₁, root₁, circ₁⟩ ⟨l₂, p₂, r₂, root₂, circ₂⟩ ⟨l₃, p₃, r₃, root₃, circ₃⟩
  obtain ⟨l, r, hq⟩ := reads_combine hop hinj closed r₁ r₂ r₃
  have words := words_commute hop hinj hq
  refine ⟨l, _, r, ?_, fun circle hc => ?_⟩
  · have hr := words L.root
    rw [root₁, root₂, root₃] at hr
    exact eq_one_of_commutes hop hinj hr
  · obtain ⟨_, _, _, _, _, hl⟩ := words circle.1
    have e₁ := circ₁ circle hc
    have e₂ := circ₂ circle hc
    have e₃ := circ₃ circle hc
    apply hinj
    have := hl ⟨L.code circle.2, p₁ circle.2⟩ ⟨L.code circle.2, p₂ circle.2⟩ ⟨L.code circle.2, p₃ circle.2⟩
      ⟨L.code circle.2, hop.onCode _ (p₁ circle.2) (p₂ circle.2) (p₃ circle.2)⟩ rfl rfl rfl
      (hop.embed_onCode _ _ _ _)
    simp only at this
    rw [this, e₁, e₂, e₃]
    exact (hop.embed_onCode _ _ _ _).symm

/-- The positions of a layout of the labelled frame: the `j`-th label is the image of the start `start j` under the
word at the address `word j`. -/
structure Positions (L : TwistLayout σ n) (m : ℕ) where
  word : Fin m → ℕ
  start : Fin m → Fin L.starts

/-- The labels of the positions at a decoded point. -/
def Positions.read {m : ℕ} (P : L.Positions m) (lists : Fin L.occurrences → Equiv.Perm σ.Slot)
    (pos : (s : Fin L.starts) → Fin (σ.size (L.code s))) : Fin m → Fin d :=
  fun j => σ.label (groupWordValue L.words (L.leafOf lists) (P.word j) ⟨L.code (P.start j), pos (P.start j)⟩)

end TwistLayout

end SymPlGH.Record.Direct
