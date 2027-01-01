module

public import SymPlGH.Decision.Even.CertEv
public import SymPlGH.Decision.Even.CertLists

/-!
# The augmented shape of an even certificate

See Section 42. The augmented shape (`evenAug`) keeps every datum of the certificate
except its matrices and further identities, to which it appends the lists, the coefficients, the unit
columns and the identities of the interval calculation. Its slots have the sizes of their roles
(`evenAug_rows_listSlot`, `evenAug_rows_coefSlot`, ...), and every value of a token list on flat
matrices boxed to their sizes is boxed to its own sizes (`mres_boxed`). A rule value whose token list
evaluates at the size of a reached type of positive dimension lies in the span of the list of that type,
by its closure identity (`mem_fspan_of_preIds`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Submodule

variable (s : Shape) (lay : EvenLayout)

/-! ### The fields of the augmented shape -/

/-- The even augmentation keeps the letter dimensions. -/
@[simp] theorem evenAug_dims : (evenAug s lay).dims = s.dims := rfl
/-- The even augmentation keeps the number of symmetric letters. -/
@[simp] theorem evenAug_nsym : (evenAug s lay).nsym = s.nsym := rfl
/-- The even augmentation keeps the reference dimension. -/
@[simp] theorem evenAug_kdim : (evenAug s lay).kdim = s.kdim := rfl
/-- The augmented shape keeps the encoding blocks. -/
@[simp] theorem evenAug_eblocks : (evenAug s lay).eblocks = s.eblocks := rfl
/-- The even augmentation keeps the encoding blocks. -/
@[simp] theorem evenAug_eblk (c l : ℕ) : (evenAug s lay).eblk c l = s.eblk c l := rfl
/-- The augmented shape keeps the listed maps `b`. -/
@[simp] theorem evenAug_bmaps : (evenAug s lay).bmaps = s.bmaps := rfl
/-- The augmented shape keeps the left action table. -/
@[simp] theorem evenAug_actL : (evenAug s lay).actL = s.actL := rfl
/-- The augmented shape keeps the right action table. -/
@[simp] theorem evenAug_actR : (evenAug s lay).actR = s.actR := rfl
/-- The even augmentation keeps the category generators. -/
@[simp] theorem evenAug_catGens : (evenAug s lay).catGens = s.catGens := rfl
/-- The even augmentation keeps the number of remainders. -/
@[simp] theorem evenAug_nrem : (evenAug s lay).nrem = s.nrem := rfl
/-- The augmented shape keeps the letter dimensions. -/
@[simp] theorem evenAug_dim (g : ℕ) : (evenAug s lay).dim g = s.dim g := rfl
/-- The even augmentation keeps the letter dimensions. -/
@[simp] theorem evenAug_cdim (c : ℕ) : (evenAug s lay).cdim c = s.cdim c := rfl
/-- The even augmentation keeps the left action slots. -/
@[simp] theorem evenAug_actLIdx (c i : ℕ) : (evenAug s lay).actLIdx c i = s.actLIdx c i := rfl
/-- The even augmentation keeps the right action slots. -/
@[simp] theorem evenAug_actRIdx (c i : ℕ) : (evenAug s lay).actRIdx c i = s.actRIdx c i := rfl

/-- The matrices of the even augmentation are those of the shape followed by the list, coefficient
    and unit matrices. -/
theorem evenAug_mats : (evenAug s lay).mats = s.mats ++ listMats s lay ++ coefMats s lay ++ unitMats lay := rfl

/-- The extra identities of the even augmentation are those of the shape followed by the closure
    and test identities. -/
theorem evenAug_extra : (evenAug s lay).extra = s.extra ++ closureIds s lay ++ testIds s lay := rfl

/-- An in-range lookup in `l₁ ++ l₂` below `|l₁|` is the lookup in `l₁`. -/
theorem getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The lookup at `|l₁| + i` in `l₁ ++ l₂` is the lookup at `i` in `l₂`. -/
theorem getD_append_right {α : Type} (l₁ l₂ : List α) (d : α) (i : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The entry at `a W + m` of the list repeating each `f x` `W` times is `f` of the `a`-th entry. -/
theorem getD_flatMap_replicate {α β : Type} (l : List α) (W : ℕ) (f : α → β) (d : β) (da : α) {a m : ℕ}
    (ha : a < l.length) (hm : m < W) :
    (l.flatMap fun x => List.replicate W (f x)).getD (a * W + m) d = f (l.getD a da) := by
  induction l generalizing a with
  | nil => exact absurd ha (Nat.not_lt_zero _)
  | cons x l ih =>
    rcases a with _ | a
    · simp only [zero_mul, zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa using hm)]
      simp [hm]
    · rw [List.flatMap_cons, show (a + 1) * W + m = (List.replicate W (f x)).length + (a * W + m) by
        simp; ring, getD_append_right, ih (by simpa using ha)]
      simp

/-- Replacing each entry by `W` copies of its image multiplies the length by `W`. -/
theorem length_flatMap_replicate {α β : Type} (l : List α) (W : ℕ) (f : α → β) :
    (l.flatMap fun x => List.replicate W (f x)).length = l.length * W := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]; ring

/-- There are `|keys| · wid` list matrices. -/
theorem matsLen_listMats : (listMats s lay).length = (keys s lay).length * wid s lay :=
  length_flatMap_replicate _ _ _

/-- The slot of a list vector has the sizes of its type. -/
theorem evenAug_getD_listSlot {t : Key} (ht : t ∈ keys s lay) {m : ℕ} (hm : m < wid s lay) :
    (evenAug s lay).mats.getD (listSlot s lay t m) (0, 0, none) = (rowsK s lay t, colsK s lay t, none) := by
  have hi := List.idxOf_lt_length_of_mem ht
  have hlt : (keys s lay).idxOf t * wid s lay + m < (listMats s lay).length := by
    rw [matsLen_listMats]; nlinarith
  rw [evenAug_mats, listSlot, base, Nat.add_assoc, List.append_assoc, List.append_assoc, getD_append_right,
    getD_append_left _ _ _ hlt, listMats, getD_flatMap_replicate _ _ _ _ (0, 0, [], 0, 0) hi hm]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]

/-- The list slot of key `t` and index `m` has the row count of `t`. -/
theorem evenAug_rows_listSlot {t : Key} (ht : t ∈ keys s lay) {m : ℕ} (hm : m < wid s lay) :
    (evenAug s lay).rows (listSlot s lay t m) = rowsK s lay t := by
  rw [Shape.rows, evenAug_getD_listSlot s lay ht hm]

/-- The list slot of key `t` and index `m` has the column count of `t`. -/
theorem evenAug_cols_listSlot {t : Key} (ht : t ∈ keys s lay) {m : ℕ} (hm : m < wid s lay) :
    (evenAug s lay).cols (listSlot s lay t m) = colsK s lay t := by
  rw [Shape.cols, evenAug_getD_listSlot s lay ht hm]

/-- Every coefficient slot of the even augmentation is an unknown `1 × 1` matrix. -/
theorem evenAug_getD_coefSlot {z m : ℕ} (hz : z < (posIds s lay).length) (hm : m < wid s lay) :
    (evenAug s lay).mats.getD (coefSlot s lay z m) (0, 0, none) = (1, 1, none) := by
  have hlt : z * wid s lay + m < (coefMats s lay).length := by
    simp only [coefMats, List.length_replicate]; nlinarith
  rw [evenAug_mats, coefSlot, base2, base, List.append_assoc (s.mats ++ listMats s lay),
    show s.mats.length + (keys s lay).length * wid s lay + z * wid s lay + m =
      (s.mats ++ listMats s lay).length + (z * wid s lay + m) by simp [matsLen_listMats]; omega,
    getD_append_right, getD_append_left _ _ _ hlt, coefMats]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_replicate_of_lt (by simpa [coefMats] using hlt)]
  rfl

/-- Every coefficient slot of the even augmentation has one row. -/
theorem evenAug_rows_coefSlot {z m : ℕ} (hz : z < (posIds s lay).length) (hm : m < wid s lay) :
    (evenAug s lay).rows (coefSlot s lay z m) = 1 := by
  rw [Shape.rows, evenAug_getD_coefSlot s lay hz hm]

/-- Every coefficient slot of the even augmentation has one column. -/
theorem evenAug_cols_coefSlot {z m : ℕ} (hz : z < (posIds s lay).length) (hm : m < wid s lay) :
    (evenAug s lay).cols (coefSlot s lay z m) = 1 := by
  rw [Shape.cols, evenAug_getD_coefSlot s lay hz hm]

/-- The even augmentation keeps the slots of the shape. -/
theorem evenAug_getD_old {k : ℕ} (hk : k < s.mats.length) :
    (evenAug s lay).mats.getD k (0, 0, none) = s.mats.getD k (0, 0, none) := by
  rw [evenAug_mats, List.append_assoc, List.append_assoc, getD_append_left _ _ _ hk]

/-- The even augmentation keeps the row counts of the shape's slots. -/
theorem evenAug_rows_old {k : ℕ} (hk : k < s.mats.length) : (evenAug s lay).rows k = s.rows k := by
  rw [Shape.rows, Shape.rows, evenAug_getD_old s lay hk]

/-- The even augmentation keeps the column counts of the shape's slots. -/
theorem evenAug_cols_old {k : ℕ} (hk : k < s.mats.length) : (evenAug s lay).cols k = s.cols k := by
  rw [Shape.cols, Shape.cols, evenAug_getD_old s lay hk]

/-- The even augmentation keeps the matrices of the shape's slots. -/
theorem evenAug_mat_old (A : ℕ → FM) {k : ℕ} (hk : k < s.mats.length) :
    (evenAug s lay).mat A k = s.mat A k := by
  rw [Shape.mat, Shape.mat, evenAug_rows_old s lay hk, evenAug_cols_old s lay hk]

/-! ### Values of token lists are boxed -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- One step of the flat matrix machine on boxed stored matrices keeps the stack boxed. -/
theorem mstep_boxed (mat : ℕ → FM) (rows cols : ℕ → ℕ) (hm : ∀ k, Boxed (rows k) (cols k) (mat k))
    (st : List (ℕ × ℕ × FM)) (hst : ∀ a ∈ st, Boxed a.1 a.2.1 a.2.2) (t : MTok)
    {st' : List (ℕ × ℕ × FM)} (h : mstep (fOps mat) rows cols (some st) t = some st') :
    ∀ a ∈ st', Boxed a.1 a.2.1 a.2.2 := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | op, k, z⟩ <;>
    rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩ <;>
    simp only [mstep, Option.some.injEq] at h <;>
    (try split_ifs at h) <;>
    (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    subst h <;>
    intro x hx <;>
    simp only [List.mem_cons] at hx hst <;>
    first
    | (rcases hx with rfl | hx
       · first
         | exact hm k
         | exact boxed_fid _
         | exact boxed_fmul _ _ _ _ _
         | exact boxed_fkron _ _ _ _ _ _
         | exact boxed_fadj _ _ _
         | exact boxed_fbox _ _ _
       · first | exact hst x (by simp_all) | simp_all)
    | simp_all

/-- Running the flat matrix machine on boxed stored matrices keeps the stack boxed. -/
theorem foldl_mstep_boxed (mat : ℕ → FM) (rows cols : ℕ → ℕ) (hm : ∀ k, Boxed (rows k) (cols k) (mat k)) :
    ∀ (ts : List MTok) (st : List (ℕ × ℕ × FM)), (∀ a ∈ st, Boxed a.1 a.2.1 a.2.2) →
      ∀ {st'}, ts.foldl (mstep (fOps mat) rows cols) (some st) = some st' → ∀ a ∈ st', Boxed a.1 a.2.1 a.2.2
  | [], st, hst, st', h => by simp only [List.foldl_nil, Option.some.injEq] at h; subst h; exact hst
  | t :: ts, st, hst, st', h => by
    rw [List.foldl_cons] at h
    rcases e : mstep (fOps mat) rows cols (some st) t with _ | st₁
    · rw [e] at h
      have : ∀ ts : List MTok, ts.foldl (mstep (fOps mat) rows cols) none = none := by
        intro ts; induction ts with
        | nil => rfl
        | cons t ts ih => rw [List.foldl_cons]; exact ih
      rw [this] at h; exact absurd h (by simp)
    · rw [e] at h
      exact foldl_mstep_boxed mat rows cols hm ts st₁ (mstep_boxed mat rows cols hm st hst t e) h

/-- **Values of token lists are boxed to their sizes.** -/
theorem mres_boxed {mat : ℕ → FM} {rows cols : ℕ → ℕ} (hm : ∀ k, Boxed (rows k) (cols k) (mat k))
    {ts : List MTok} {r c : ℕ} {F : FM} (h : mres (fOps mat) rows cols ts = some (r, c, F)) : Boxed r c F := by
  unfold mres at h
  rcases e : ts.foldl (mstep (fOps mat) rows cols) (some []) with _ | _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
    rw [e] at h <;> simp at h
  subst h
  exact foldl_mstep_boxed mat rows cols hm ts [] (by simp) e (r, c, F) (List.mem_singleton_self _)

/-- Every matrix of a shape is boxed at its listed dimensions. -/
theorem boxed_mat (s' : Shape) (A : ℕ → FM) (k : ℕ) : Boxed (s'.rows k) (s'.cols k) (s'.mat A k) :=
  boxed_fbox _ _ _

/-! ### Closure identities give spans -/

/-- The Kronecker product of a `1 × 1` matrix `C` with a boxed `L` is `C₀₀ • L`. -/
theorem fkron_one_one {r c : ℕ} {C L : FM} (hL : Boxed r c L) : fkron 1 1 r c C L = C 0 0 • L :=
  SymPlGH.Decision.Compile.fkron_one_one hL

/-- A boxed matrix with a zero size is zero. -/
theorem boxed_zero_dim {r c : ℕ} {F : FM} (hF : Boxed r c F) (h : r * c = 0) : F = 0 := by
  funext i j
  refine hF i j fun hij => ?_
  rcases Nat.mul_eq_zero.mp h with h | h <;> omega

variable {s lay}

/-- A nonempty sum of programs whose values lie in a subspace evaluates to a value in the subspace. -/
theorem sumToks_ev {o : MOps FM} {rows cols : ℕ → ℕ} (hadd : ∀ r c A B, o.add r c A B = fbox r c (A + B))
    {R C : ℕ} (S : Submodule ℂ FM) :
    ∀ (ts : List (List MTok)), ts ≠ [] →
      (∀ t ∈ ts, ∃ G, Ev o rows cols t (R, C, G) ∧ G ∈ S ∧ Boxed R C G) →
      ∃ G, Ev o rows cols (sumToks ts) (R, C, G) ∧ G ∈ S ∧ Boxed R C G
  | [], h, _ => absurd rfl h
  | [t], _, ht => ht t (by simp)
  | t :: u :: l, _, ht => by
    obtain ⟨G₁, e₁, m₁, b₁⟩ := ht t (by simp)
    obtain ⟨G₂, e₂, m₂, b₂⟩ := sumToks_ev hadd S (u :: l) (by simp) fun x hx => ht x (by simp [hx])
    refine ⟨G₁ + G₂, ?_, S.add_mem m₁ m₂, b₁.add b₂⟩
    have := e₁.add e₂ rfl rfl
    rw [hadd, fbox_of_boxed (b₁.add b₂)] at this
    exact this

/-- **A rule value whose tokens evaluate at a reached type lies in the span of its list**, by the
closure identity of Theorem 42.2. -/
theorem mem_fspan_of_preIds (A : ℕ → FM) (hEx : (evenAug s lay).Extra A) {lhs : List MTok} {key : Key}
    (hmem : (lhs, key) ∈ preIds s lay) (hk : key ∈ keys s lay) {F : FM}
    (hev : Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols lhs
      (rowsK s lay key, colsK s lay key, F)) :
    F ∈ FSpan ((listSlots s lay key).map ((evenAug s lay).mat A)) := by
  have hF := mres_boxed (boxed_mat _ A) hev.mres
  by_cases hn : nOf s lay key = 0
  · rw [boxed_zero_dim hF hn]; exact zero_mem _
  have hpos : (lhs, key) ∈ posIds s lay := List.mem_filter.mpr ⟨hmem, by simp only [decide_eq_true_eq]; omega⟩
  obtain ⟨z, hz, hzeq⟩ := List.mem_iff_getElem.mp hpos
  have hmemZ : ((lhs, key), z) ∈ (posIds s lay).zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨z, by simpa using hz, by simp [hzeq]⟩
  have hid : (lhs, spanToks s lay z key) ∈ (evenAug s lay).extra := by
    rw [evenAug_extra]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmemZ, rfl⟩))
  obtain ⟨r, c, F', G, h1, h2, h3⟩ := hEx _ hid
  rw [hev.mres] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  -- the value of the span tokens
  have hw : nOf s lay key ≤ wid s lay :=
    le_foldr_max (List.mem_map_of_mem hk)
  have hterms : ∀ t ∈ (List.range (nOf s lay key)).map (fun m => bin (slotTok (coefSlot s lay z m))
      (slotTok (listSlot s lay key m)) 3), ∃ G, Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
        (evenAug s lay).cols t (rowsK s lay key, colsK s lay key, G) ∧
        G ∈ FSpan ((listSlots s lay key).map ((evenAug s lay).mat A)) ∧
        Boxed (rowsK s lay key) (colsK s lay key) G := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    have hm' : m < nOf s lay key := List.mem_range.mp hm
    have hmw : m < wid s lay := lt_of_lt_of_le hm' hw
    have e := (ev_slot (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
      (cols := (evenAug s lay).cols) (coefSlot s lay z m)).kron (ev_slot (listSlot s lay key m))
    rw [evenAug_rows_coefSlot s lay hz hmw, evenAug_cols_coefSlot s lay hz hmw,
      evenAug_rows_listSlot s lay hk hmw, evenAug_cols_listSlot s lay hk hmw] at e
    have hL : Boxed (rowsK s lay key) (colsK s lay key) ((evenAug s lay).mat A (listSlot s lay key m)) := by
      have := boxed_mat (evenAug s lay) A (listSlot s lay key m)
      rwa [evenAug_rows_listSlot s lay hk hmw, evenAug_cols_listSlot s lay hk hmw] at this
    simp only [one_mul, fOps] at e
    refine ⟨_, e, ?_, ?_⟩
    · rw [fkron_one_one hL]
      exact smul_mem _ _ (subset_span (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩))
    · rw [fkron_one_one hL]; exact hL.smul _
  have hne : (List.range (nOf s lay key)).map (fun m => bin (slotTok (coefSlot s lay z m))
      (slotTok (listSlot s lay key m)) 3) ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; exact hn
  obtain ⟨G', eG, mG, bG⟩ := sumToks_ev (fun _ _ _ _ => rfl) _ _ hne hterms
  have h2' : mres (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols
      (spanToks s lay z key) = _ := h2
  rw [spanToks, eG.mres] at h2'
  simp only [Option.some.injEq, Prod.mk.injEq] at h2'
  replace h2 := h2'
  obtain ⟨-, -, rfl⟩ := h2
  rw [fbox_of_boxed hF, fbox_of_boxed bG] at h3
  rw [h3]; exact mG

end SymPlGH.Decision.Even.Cert
