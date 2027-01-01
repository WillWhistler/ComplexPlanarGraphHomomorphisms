module

public import SymPlGH.Decision.Even.CertWitness
public import SymPlGH.Decision.Even.CertAugComp
public import SymPlGH.Decision.Compile.Bal.Graded.IdHolds

/-!
# The closure identities from a closed family of spans

In the sentence of a certificate of the even case (Section 42.1) the closure of the tree spaces under the rules is
expressed by lists and unknown coefficients: every rule value on members of the lists is a combination of the list
of the receiving type. In the existence half of Theorem 42.2 the actual tree spaces supply the lists.
Let `W t` be spaces of flat matrices boxed to the sizes of the reached types `t`, closed under the rule
values: whenever the list slots hold vectors of the spaces, every rule value lies in the space of its
receiving type. Choosing for every type a list spanning its space (`exists_spanning_list`) and, for every
closure identity, the coefficients of its rule value in that list, all closure identities of the augmented
shape hold (`exists_closure_lists`). The rule values do not read the coefficient slots (`preIds_reads`),
so the coefficients may be chosen after the lists.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.RealTest

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM}

/-- The value at a slot below the coefficients does not depend on the coefficients. -/
theorem fill_indep {v : Key → ℕ → FM} {a a' : ℕ → ℕ → ℂ} {k : ℕ} (hk : k < base2 s lay) :
    fillA s lay A v a k = fillA s lay A v a' k := by
  simp only [fillA, hk, ↓reduceIte]

/-- The Kronecker product of a scalar matrix with a boxed matrix is the scalar multiple. -/
theorem fkron_cM {r c : ℕ} (x : ℂ) {V : FM} (hV : Boxed r c V) : fkron 1 1 r c (cM x) V = x • V := by
  rw [fkron_one_one hV]
  simp [cM]

/-- A scalar multiple of a boxed matrix is boxed. -/
theorem boxed_smul {r c : ℕ} (x : ℂ) {F : FM} (h : Boxed r c F) : Boxed r c (x • F) := by
  intro i j hij
  simp [h i j hij]

/-- A list sum of matrices all boxed at `r × c` is boxed at `r × c`. -/
theorem boxed_list_sum {r c : ℕ} : ∀ l : List FM, (∀ F ∈ l, Boxed r c F) → Boxed r c l.sum
  | [], _ => fun _ _ _ => rfl
  | F :: l, h => by
    intro i j hij
    simp only [List.sum_cons, Pi.add_apply, h F List.mem_cons_self i j hij,
      boxed_list_sum l (fun G hG => h G (List.mem_cons_of_mem _ hG)) i j hij, add_zero]

/-- A sum of token terms evaluating at one size evaluates to the sum of their values. -/
theorem ev_sumToks {o : MOps FM} {rows cols : ℕ → ℕ} (ho : ∀ r c F G, o.add r c F G = fbox r c (F + G))
    {r c : ℕ} {T : ℕ → List MTok} {F : ℕ → FM} (hF : ∀ m, Boxed r c (F m)) :
    ∀ (l : List ℕ), l ≠ [] → (∀ m ∈ l, Ev o rows cols (T m) (r, c, F m)) →
      Ev o rows cols (sumToks (l.map T)) (r, c, (l.map F).sum)
  | [], h, _ => absurd rfl h
  | [m], _, hT => by
    have := hT m (List.mem_singleton_self m)
    simpa [sumToks] using this
  | m :: m' :: l, _, hT => by
    have ih := ev_sumToks ho hF (m' :: l) (List.cons_ne_nil _ _) fun x hx => hT x (List.mem_cons_of_mem _ hx)
    have hm := hT m List.mem_cons_self
    have := Ev.add hm ih rfl rfl
    refine this.congr ?_
    simp only [List.map_cons, List.sum_cons, ho]
    congr 2
    have hs : Boxed r c ((m' :: l).map F).sum :=
      boxed_list_sum _ fun G hG => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hG; exact hF y
    refine fbox_of_boxed ?_
    intro i j hij
    simp only [Pi.add_apply]
    rw [hF m i j hij, zero_add]
    exact hs i j hij

/-- The span program of a key evaluates to the combination of its listed values with the given
    coefficients. -/
theorem ev_spanToks {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ} {z : ℕ} {t : Key}
    (hz : z < (posIds s lay).length) (ht : t ∈ keys s lay) (hn : 0 < nOf s lay t)
    (hv : ∀ m < nOf s lay t, Boxed (rowsK s lay t) (colsK s lay t) (v t m)) :
    Ev (fOps ((evenAug s lay).mat (fillA s lay A v a))) (evenAug s lay).rows (evenAug s lay).cols
      (spanToks s lay z t)
      (rowsK s lay t, colsK s lay t, ((List.range (nOf s lay t)).map fun m => a z m • v t m).sum) := by
  have hw := nOf_le_wid ht
  unfold spanToks
  refine ev_sumToks (T := fun m => bin (slotTok (coefSlot s lay z m)) (slotTok (listSlot s lay t m)) 3)
    (F := fun m => if m < nOf s lay t then a z m • v t m else 0) (r := rowsK s lay t) (c := colsK s lay t)
    (fun _ _ _ _ => rfl) ?_ _ ?_ ?_ |>.congr ?_
  · intro m
    split_ifs with hm
    · exact boxed_smul _ (hv m hm)
    · intro _ _ _; rfl
  · simp only [ne_eq, List.range_eq_nil]; omega
  · intro m hm
    have hm' := List.mem_range.1 hm
    have hmw : m < wid s lay := lt_of_lt_of_le hm' hw
    have e := Ev.kron (o := fOps ((evenAug s lay).mat (fillA s lay A v a))) (rows := (evenAug s lay).rows)
      (cols := (evenAug s lay).cols) (ev_slot (coefSlot s lay z m)) (ev_slot (listSlot s lay t m))
    refine e.congr ?_
    rw [evenAug_rows_coefSlot s lay hz hmw, evenAug_cols_coefSlot s lay hz hmw,
      evenAug_rows_listSlot s lay ht hmw, evenAug_cols_listSlot s lay ht hmw]
    simp only [one_mul, fOps, Shape.mat, evenAug_rows_coefSlot s lay hz hmw, evenAug_cols_coefSlot s lay hz hmw,
      evenAug_rows_listSlot s lay ht hmw, evenAug_cols_listSlot s lay ht hmw, fill_coef hz hmw,
      fill_list ht hm', fbox_of_boxed (boxed_cM _), fbox_of_boxed (hv m hm'), hm', ↓reduceIte]
    rw [fkron_cM _ (hv m hm')]
  · congr 2
    apply congrArg
    apply List.map_congr_left
    intro m hm
    simp [List.mem_range.1 hm]

/-- **The closure identities from a closed family of spans** (Theorem 42.2, existence). -/
theorem exists_closure_lists (hok : LayOK s lay) (heb : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
    (W : Key → Submodule ℂ FM) (hW : ∀ t, W t ≤ boxSub (rowsK s lay t) (colsK s lay t))
    (hclosed : ∀ v : Key → ℕ → FM, (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      ∀ x ∈ posIds s lay, ∃ F ∈ W x.2, mres (fOps ((evenAug s lay).mat (fillA s lay A v (fun _ _ => 0))))
        (evenAug s lay).rows (evenAug s lay).cols x.1 = some (rowsK s lay x.2, colsK s lay x.2, F)) :
    ∃ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) ∧
      ∀ e ∈ closureIds s lay, ∃ (r c : ℕ) (F G : FM),
        mres (fOps ((evenAug s lay).mat (fillA s lay A v a))) (evenAug s lay).rows (evenAug s lay).cols e.1 =
          some (r, c, F) ∧
        mres (fOps ((evenAug s lay).mat (fillA s lay A v a))) (evenAug s lay).rows (evenAug s lay).cols e.2 =
          some (r, c, G) ∧ fbox r c F = fbox r c G := by
  -- the lists
  have hspan := fun t => exists_spanning_list (W t) (hW t)
  choose vec hvec hspan' using hspan
  let v : Key → ℕ → FM := fun t m => if h : m < nOf s lay t then vec t ⟨m, h⟩ else 0
  have hvW : ∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t := by
    intro t _ m hm
    simp only [v, hm, dite_true]
    exact hvec t _
  have hvB : ∀ t ∈ keys s lay, ∀ m < nOf s lay t, Boxed (rowsK s lay t) (colsK s lay t) (v t m) :=
    fun t ht m hm => hW t (hvW t ht m hm)
  -- the coefficients
  have hval := hclosed v hvW
  have hcoef : ∀ z, ∃ c : ℕ → ℂ, ∀ (hz : z < (posIds s lay).length),
      ∃ F ∈ W ((posIds s lay)[z]).2, mres (fOps ((evenAug s lay).mat (fillA s lay A v (fun _ _ => 0))))
        (evenAug s lay).rows (evenAug s lay).cols ((posIds s lay)[z]).1 =
          some (rowsK s lay ((posIds s lay)[z]).2, colsK s lay ((posIds s lay)[z]).2, F) ∧
        F = ((List.range (nOf s lay ((posIds s lay)[z]).2)).map fun m => c m • v ((posIds s lay)[z]).2 m).sum := by
    intro z
    by_cases hz : z < (posIds s lay).length
    · obtain ⟨F, hF, hm⟩ := hval _ (List.getElem_mem hz)
      obtain ⟨c, hc⟩ := hspan' _ F hF
      refine ⟨fun m => if h : m < nOf s lay ((posIds s lay)[z]).2 then c ⟨m, h⟩ else 0, fun _ => ⟨F, hF, hm, ?_⟩⟩
      rw [hc, sum_range_fin]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) < nOf s lay ((posIds s lay)[z]).2 := i.isLt
      simp only [v, hi, dite_true]
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
  choose a ha using hcoef
  refine ⟨v, a, hvW, ?_⟩
  intro e he
  unfold closureIds at he
  rw [zipIdx_eq_map_range ([], (0, 0, [], 0, 0)), List.map_map] at he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  have hz' := List.mem_range.1 hz
  obtain ⟨F, hF, hm, hFe⟩ := ha z hz'
  have hx : (posIds s lay).getD z ([], (0, 0, [], 0, 0)) = (posIds s lay)[z] := List.getD_eq_getElem _ _ hz'
  have hmem : (posIds s lay)[z] ∈ preIds s lay := List.mem_of_mem_filter (List.getElem_mem hz')
  have hpos : 0 < nOf s lay ((posIds s lay)[z]).2 := by
    have := List.of_mem_filter (List.getElem_mem hz')
    simpa using this
  have hkey := preIds_keys hok heb _ hmem
  simp only [Function.comp_apply, hx]
  refine ⟨_, _, F, _, ?_, (ev_spanToks hz' hkey hpos (hvB _ hkey)).mres, ?_⟩
  · rw [← hm]
    exact mres_congr fun k hk => by
      simp only [Shape.mat]
      rw [fill_indep (preIds_reads hok heb _ hmem k hk)]
  · rw [hFe]

/-- The pair of a further identity holds at an assignment: the identity holds at the flat matrices of the shape
(`Graded.IdHolds`). -/
def PairHolds (s' : Shape) (Λ : ℕ → FM) (e : List MTok × List MTok) : Prop :=
  Graded.IdHolds (s'.mat Λ) s'.rows s'.cols e

/-- **The augmented sentence holds for the actual spans** (Theorem 42.2, existence): if the old slots
carry boxed matrices with the literals of the shape, every assignment of the augmented shape that keeps them
and puts list vectors of the spaces `W` carries passing data of the word problem (`hbase`), the spaces are
closed under the rule values (`hclosed`) and pass the test identities (`htests`), then the augmented
sentence of the certificate holds. -/
theorem evenAug_holds_of_spans (L : List ℝ) (hok : LayOK s lay)
    (heb : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
    (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A)
    (W : Key → Submodule ℂ FM) (hW : ∀ t, W t ≤ boxSub (rowsK s lay t) (colsK s lay t))
    (hclosed : ∀ v : Key → ℕ → FM, (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      ∀ x ∈ posIds s lay, ∃ F ∈ W x.2, mres (fOps ((evenAug s lay).mat (fillA s lay A v (fun _ _ => 0))))
        (evenAug s lay).rows (evenAug s lay).cols x.1 = some (rowsK s lay x.2, colsK s lay x.2, F))
    (htests : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      ∀ e ∈ testIds s lay, PairHolds (evenAug s lay) (fillA s lay A v a) e)
    (hbase : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      (∀ e ∈ s.extra, PairHolds (evenAug s lay) (fillA s lay A v a) e) ∧
      (evenAug s lay).ActionChecks (fillA s lay A v a) ∧ (evenAug s lay).SymChecks (fillA s lay A v a) ∧
      ∃ (M : Model (evenAug s lay) (fillA s lay A v a)) (Dt : M.WData), Dt.Matches ∧ M.ListedChecksAt Dt) :
    ((evenAug s lay).compileV []).Holds (envOf L) := by
  obtain ⟨v, a, hvW, hcl⟩ := exists_closure_lists hok heb W hW hclosed
  obtain ⟨hex, ha, hsym, M, Dt, hD, hc⟩ := hbase v a hvW
  refine Shape.compileV_of_listed (evenAug s lay) [] L
    (fillA_boxed hb (fun t ht m hm => hW t (hvW t ht m hm))) (fillA_lits hl) ?_ ha hsym M hD hc
    (fun t ht => absurd ht (List.not_mem_nil))
  intro e he
  rw [evenAug_extra] at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · exact hex e he
    · exact hcl e he
  · exact htests v a hvW e he

/-- **The matrices that make the augmented sentence true, with their lists**: under the hypotheses of
`evenAug_holds_of_spans`, there are list vectors `v` in the spaces `W` and coefficients `a` such that the filled
matrices are boxed, have the literal entries, satisfy every identity of the augmented shape, and pass the checks of
`hbase`. -/
theorem evenAug_witness_of_spans (L : List ℝ) (hok : LayOK s lay)
    (heb : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
    (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A)
    (W : Key → Submodule ℂ FM) (hW : ∀ t, W t ≤ boxSub (rowsK s lay t) (colsK s lay t))
    (hclosed : ∀ v : Key → ℕ → FM, (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      ∀ x ∈ posIds s lay, ∃ F ∈ W x.2, mres (fOps ((evenAug s lay).mat (fillA s lay A v (fun _ _ => 0))))
        (evenAug s lay).rows (evenAug s lay).cols x.1 = some (rowsK s lay x.2, colsK s lay x.2, F))
    (htests : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      ∀ e ∈ testIds s lay, PairHolds (evenAug s lay) (fillA s lay A v a) e)
    {B : (Key → ℕ → FM) → (ℕ → ℕ → ℂ) → Prop}
    (hbase : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) →
      (∀ e ∈ s.extra, PairHolds (evenAug s lay) (fillA s lay A v a) e) ∧ B v a) :
    ∃ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ W t) ∧
      (∀ k, Boxed ((evenAug s lay).rows k) ((evenAug s lay).cols k) (fillA s lay A v a k)) ∧
      (evenAug s lay).Lits L (fillA s lay A v a) ∧ (evenAug s lay).Extra (fillA s lay A v a) ∧ B v a := by
  obtain ⟨v, a, hvW, hcl⟩ := exists_closure_lists hok heb W hW hclosed
  obtain ⟨hex, hB⟩ := hbase v a hvW
  refine ⟨v, a, hvW, fillA_boxed hb (fun t ht m hm => hW t (hvW t ht m hm)), fillA_lits hl, ?_, hB⟩
  intro e he
  rw [evenAug_extra] at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · exact hex e he
    · exact hcl e he
  · exact htests v a hvW e he

end SymPlGH.Decision.Even.Cert
