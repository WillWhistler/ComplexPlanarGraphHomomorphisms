module

public import SymPlGH.Decision.Compile.Bal.Spanning

/-!
# Query lists for given data

Lemma 43.1, computing the list, for fixed data in a model. The maps between two
objects of a category with a flat reading form a finite-dimensional space
(`FlatCat.finiteDimensional`), so finitely many diagrams span the symmetric maps between two words
(`Model.exists_spanning_terms`). The pairs of words of the spaces `H` tested by the listed checks are
finitely many (`Model.hpairs`); listing spanning diagrams for each of them
(`Shape.withQueries`) gives a shape whose listed diagrams span every tested space
(`Model.spanChecks_withQ`), and data passing the checks of the word lemma then pass the listed checks
of that shape (`Model.exists_listedChecks`). The model and the data do not depend on the query list
(`Model.withQ`, `Model.WData.withQ`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

universe u v

namespace FlatCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C}

/-- The entries of a flat matrix inside a box. -/
def boxRestrict (m n : ℕ) : FM →ₗ[ℂ] (Fin m → Fin n → ℂ) where
  toFun F i j := F i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The maps between two objects with a flat reading form a finite-dimensional space.** -/
theorem finiteDimensional (r : FlatCat d) (X Y : C) : FiniteDimensional ℂ (X ⟶ Y) := by
  refine FiniteDimensional.of_injective
    ((boxRestrict (szL r.dim (r.ol Y)) (szL r.dim (r.ol X))).comp (r.read (X := X) (Y := Y))) ?_
  intro f g h
  apply r.read_injective
  refine Boxed.ext (r.boxed f) (r.boxed g) fun i hi j hj => ?_
  exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩

end FlatCat

namespace Shape

variable (s : Shape)

/-- **The shape `s` with the diagram lists `qs` for its queries.** -/
def withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) : Shape :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.1, qs, s.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2)

/-- The queries of a shape with queries `qs` are `qs`. -/
theorem queries_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    (s.withQueries qs).queries = qs := rfl

/-- The remainder indices, with `R₀` first. -/
def remList : List (Option s.Rem) := none :: (List.finRange s.nrem).map some

/-- Every remainder position is listed. -/
theorem mem_remList (i : Option s.Rem) : i ∈ s.remList := by
  cases i with
  | none => exact List.mem_cons_self
  | some l => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)

/-- All entries of the decompositions. -/
def eall : List (ℕ × List ℕ × ℕ) := s.eblocks.flatten.flatten

/-- Every encoding block entry of a pair lies in the list of all encoding block entries. -/
theorem mem_eall {i l : ℕ} {x : ℕ × List ℕ × ℕ} (hx : x ∈ s.eblk i l) : x ∈ s.eall := by
  unfold eblk at hx
  unfold eall
  have hg : ∀ {α : Type} {L : List (List α)} {n : ℕ} {y : α}, y ∈ L.getD n [] → ∃ r ∈ L, y ∈ r := by
    intro α L n y hy
    rcases hn : L[n]? with _ | r
    · simp [List.getD_eq_getElem?_getD, hn] at hy
    · rw [List.getD_eq_getElem?_getD, hn, Option.getD_some] at hy
      exact ⟨r, List.mem_of_getElem? hn, hy⟩
  obtain ⟨bl, hbl, hx'⟩ := hg hx
  obtain ⟨row, hrow, hbl'⟩ := hg hbl
  exact List.mem_flatten.2 ⟨bl, List.mem_flatten.2 ⟨row, hrow, hbl'⟩, hx'⟩

/-- The canonical symmetric word of the code of a symmetric word is the word. -/
theorem canonS_encW (U : Word s.Sym) : s.canonS (encW (wN U)) = U := by
  rw [canonS, decW_encW]; exact wS_wN s U

end Shape

/-- If two lists are related entrywise, every member of the first is related to some member of the
    second. -/
theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hl, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := exists_of_forall₂ hl a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- **The model at another query list**: models do not depend on the queries. -/
def withQ (qs : List (List ℕ × List ℕ × List (List ℕ))) : Model (s.withQueries qs) A where
  C := M.C
  cat := M.cat
  mon := M.mon
  preadd := M.preadd
  lin := M.lin
  mpre := M.mpre
  mlin := M.mlin
  d := M.d
  r := M.r
  Lt := M.Lt
  ol_Lt := M.ol_Lt
  u_eq := M.u_eq
  dim_eq := M.dim_eq
  lact_one := M.lact_one
  ract_one := M.ract_one
  lact_cons := M.lact_cons
  ract_cons := M.ract_cons
  fProgram_single := M.fProgram_single
  fProgram_cons := M.fProgram_cons

variable {M}

/-- The data at another query list. -/
def WData.withQ (Dt : M.WData) (qs : List (List ℕ × List ℕ × List (List ℕ))) : (M.withQ qs).WData :=
  ⟨Dt.P, Dt.bs, Dt.E, Dt.gens, Dt.G⟩

variable {Dt : M.WData} (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- Replacing the queries does not change the codes of remainder positions. -/
theorem ocode_withQ (i : Option s.Rem) : (s.withQueries qs).ocode i = s.ocode i := by
  cases i <;> rfl

/-- Matching data still match after changing the queries. -/
theorem WData.Matches.withQ (hD : Dt.Matches) : (Dt.withQ qs).Matches where
  swap := hD.swap
  remPass := hD.remPass
  bs_to {i j} x := by
    obtain ⟨b, hb, h1, h2, h3, h4⟩ := hD.bs_to (i := i) (j := j) x
    exact ⟨b, hb, h1.trans (ocode_withQ (s := s) qs i).symm, h2.trans (ocode_withQ (s := s) qs j).symm, h3, h4⟩
  bs_from b hb i j h1 h2 :=
    hD.bs_from b hb i j (h1.trans (ocode_withQ (s := s) qs i)) (h2.trans (ocode_withQ (s := s) qs j))
  blocks i l := by
    have h := hD.blocks i l
    rw [← ocode_withQ (s := s) qs i] at h
    exact h
  gens := hD.gens
  G := hD.G

/-- A model with correctly read slots still has them after changing the queries. -/
theorem SlotsRead.withQ (hS : M.SlotsRead) : (M.withQ qs).SlotsRead where
  swap := hS.swap
  remPass := hS.remPass
  bmap b hb i j h1 h2 :=
    hS.bmap b hb i j (h1.trans (ocode_withQ (s := s) qs i)) (h2.trans (ocode_withQ (s := s) qs j))
  block i l x hx := hS.block i l x (by rw [← ocode_withQ (s := s) qs i]; exact hx)
  symGen := hS.symGen
  catGen := hS.catGen

/-- Changing the queries of a model does not change the value of a term. -/
theorem tv_withQ : ∀ t : UTm, (M.withQ qs).tv t = M.tv t
  | .id _ => rfl
  | .comp f g => by
    rw [Model.tv, Model.tv, tv_withQ f, tv_withQ g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨U', V', ψ⟩ <;> rfl
  | .tensor f g => by
    rw [Model.tv, Model.tv, tv_withQ f, tv_withQ g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨U', V', ψ⟩ <;> rfl
  | .adj f => by
    rw [Model.tv, Model.tv, tv_withQ f]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rfl
  | .assoc _ _ _ => rfl
  | .assocI _ _ _ => rfl
  | .lu _ => rfl
  | .luI _ => rfl
  | .ru _ => rfl
  | .ruI _ => rfl
  | .gen _ => rfl

variable (M Dt)

/-- The pairs of words of the spaces `H` tested by the listed checks. -/
def needed : List (Word s.Sym × Word s.Sym) :=
  (s.bmaps.flatMap fun b => s.bmaps.map fun b' =>
    (Word.tensor (s.canonS b.2.2.1) (s.canonS b'.2.2.1), Word.empty)) ++
  (s.bmaps.map fun b => (Word.empty, s.canonS b.2.2.1)) ++
  (s.bmaps.flatMap fun b => s.eall.flatMap fun x => s.eall.map fun y =>
    (Word.tensor (s.canonS x.2.1) (s.canonS b.2.2.1), Word.tensor (s.canonS y.2.1) Word.empty)) ++
  (s.eall.flatMap fun x => s.eall.map fun y => (s.canonS x.2.1, s.canonS y.2.1)) ++
  (s.allSym.map fun g => (s.canonS g.1, s.canonS g.2.1)) ++
  (s.catGens.flatMap fun e => s.remList.flatMap fun i =>
    (enc Dt.P Dt.E (s.canonG e.1) i .empty).flatMap fun q =>
      (enc Dt.P Dt.E (s.canonG e.2.1) i .empty).map fun q' => (q.2.1, q'.2.1))

/-- The pairs of words whose symmetric maps enter the spaces `H` of the needed pairs. -/
def hpairs : List (Word s.Sym × Word s.Sym) :=
  (M.needed Dt).flatMap fun p =>
    (p.1, Word.tensor Word.empty p.2) :: s.bmaps.map fun b => (p.1, Word.tensor (s.canonS b.2.2.1) p.2)

variable {M Dt}

/-- Changing the queries does not change the pairs of the spaces `H`. -/
theorem hpairs_withQ (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    (M.withQ qs).hpairs (Dt.withQ qs) = M.hpairs Dt := rfl

/-- The pairs of words used by `H(iU, jV)` are spanned once the pairs of `hpairs` are. -/
theorem spansH_of (h : ∀ p ∈ M.hpairs Dt, M.SpanAt Dt p.1 p.2) {i : Option s.Rem} {U : Word s.Sym}
    {j : Option s.Rem} {V : Word s.Sym} (hp : (U, V) ∈ M.needed Dt) : M.SpansH Dt i U j V := by
  refine ⟨fun b hb _ _ => h (U, .tensor (s.canonS b.2.2.1) V) ?_, fun _ => h (U, .tensor .empty V) ?_⟩
  · exact List.mem_flatMap.2 ⟨_, hp, List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, hb, rfl⟩)⟩
  · exact List.mem_flatMap.2 ⟨_, hp, List.mem_cons_self⟩

/-- In matching data, the word of every block of a decomposition is the canonical word of an
    encoding block entry. -/
theorem word_of_block (hD : Dt.Matches) {i : Option s.Rem} {l : s.Rem}
    {x : Block M.R M.D (rem M.R i ⊗ M.R l)} (hx : x ∈ Dt.E.blocks i l) :
    ∃ e ∈ s.eall, x.2.1 = s.canonS e.2.1 := by
  obtain ⟨e, he, hr⟩ := exists_of_forall₂ (hD.blocks i l) x hx
  exact ⟨e, s.mem_eall he, hr.2.1⟩

/-- **Spanning pairs of words give spanned checks.** -/
theorem spanChecks_of (hD : Dt.Matches) (h : ∀ p ∈ M.hpairs Dt, M.SpanAt Dt p.1 p.2) :
    M.SpanChecks Dt := by
  have key : ∀ {i j : Option s.Rem} {U V : Word s.Sym}, (U, V) ∈ M.needed Dt → M.SpansH Dt i U j V :=
    fun hp => spansH_of h hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k x y
    obtain ⟨b, hb, -, -, hw, -⟩ := hD.bs_to x
    obtain ⟨b', hb', -, -, hw', -⟩ := hD.bs_to y
    refine key ?_
    rw [hw, hw']
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨b', hb', rfl⟩⟩)))))
  · intro i j x
    obtain ⟨b, hb, -, -, hw, -⟩ := hD.bs_to x
    refine key ?_
    rw [hw]
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨b, hb, rfl⟩)))))
  · intro i j b l x hx y hy
    obtain ⟨c, hc, -, -, hw, -⟩ := hD.bs_to b
    obtain ⟨ex, hex, hxw⟩ := word_of_block hD hx
    obtain ⟨ey, hey, hyw⟩ := word_of_block hD hy
    refine key ?_
    rw [hw, hxw, hyw]
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨c, hc,
      List.mem_flatMap.2 ⟨ex, hex, List.mem_map.2 ⟨ey, hey, rfl⟩⟩⟩))))
  · intro i m x hx y hy
    obtain ⟨ex, hex, hxw⟩ := word_of_block hD hx
    obtain ⟨ey, hey, hyw⟩ := word_of_block hD hy
    refine key ?_
    rw [hxw, hyw]
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨ex, hex, List.mem_map.2 ⟨ey, hey, rfl⟩⟩)))
  · intro i m m' b x hx y hy
    obtain ⟨c, hc, -, -, hw, -⟩ := hD.bs_to b
    obtain ⟨ex, hex, hxw⟩ := word_of_block hD hx
    obtain ⟨ey, hey, hyw⟩ := word_of_block hD hy
    refine key ?_
    rw [hw, hxw, hyw]
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨c, hc,
      List.mem_flatMap.2 ⟨ex, hex, List.mem_map.2 ⟨ey, hey, rfl⟩⟩⟩))))
  · intro l U V g hg
    obtain ⟨e, he, hU, hV, -⟩ := (hD.gens U V g).1 hg
    refine key ?_
    rw [hU, hV]
    simp only [needed, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.2 ⟨e, he, rfl⟩))
  · intro X Y g hg i q₀ h₀ q₀' h₀'
    obtain ⟨e, he, hX, hY, -⟩ := (hD.G X Y g).1 hg
    subst hX hY
    refine key ?_
    simp only [needed, List.mem_append]
    exact Or.inr (List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨i, s.mem_remList i,
      List.mem_flatMap.2 ⟨q₀, h₀, List.mem_map.2 ⟨q₀', h₀', rfl⟩⟩⟩⟩)

/-- The query entry of a pair of words with the diagrams `ts`. -/
def qentry (p : Word s.Sym × Word s.Sym) (ts : List UTm) : List ℕ × List ℕ × List (List ℕ) :=
  (encW (wN p.1), encW (wN p.2), ts.map encT)

/-- **Listed diagrams spanning a pair of words span its symmetric maps.** -/
theorem spanAt_withQ {U V : Word s.Sym} {ts : List UTm}
    (hts : ∀ σ ∈ Dt.sym.S U V, σ ∈ Submodule.span ℂ {f | ∃ t ∈ ts, M.tv t = some ⟨U, V, f⟩})
    (hq : qentry (U, V) ts ∈ qs) : (M.withQ qs).SpanAt (Dt.withQ qs) U V := by
  intro σ hσ
  refine Submodule.span_mono ?_ (hts σ hσ)
  rintro f ⟨t, ht, hf⟩
  show f ∈ (M.withQ qs).lvals U V
  unfold lvals
  refine List.mem_flatMap.2 ⟨qentry (U, V) ts, hq, ?_⟩
  have hc : (s.withQueries qs).canonS (qentry (U, V) ts).1 = U ∧
      (s.withQueries qs).canonS (qentry (U, V) ts).2.1 = V :=
    ⟨s.canonS_encW U, s.canonS_encW V⟩
  split
  · refine List.mem_filterMap.2 ⟨encT t, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
    rw [decT_encT, Option.bind_some, tv_withQ]
    exact (M.withQ qs).atUV_eq.2 hf
  · exact absurd hc ‹_›

variable (M Dt)
/-- **Some query list spans every space tested by the listed checks.** -/
theorem exists_spanChecks (hS : M.SlotsRead) (hD : Dt.Matches) :
    ∃ qs, (M.withQ qs).SpanChecks (Dt.withQ qs) := by
  have key : ∀ p : Word s.Sym × Word s.Sym, ∃ ts : List UTm, ∀ σ ∈ Dt.sym.S p.1 p.2,
      σ ∈ Submodule.span ℂ {f | ∃ t ∈ ts, M.tv t = some ⟨p.1, p.2, f⟩} := fun p => by
    have := FlatCat.finiteDimensional M.r (real M.D p.1) (real M.D p.2)
    obtain ⟨ts, -, h⟩ := M.exists_spanning_terms hS hD p.1 p.2
    exact ⟨ts, h⟩
  choose ts hts using key
  refine ⟨(M.hpairs Dt).map fun p => qentry p (ts p), spanChecks_of (hD.withQ _) fun p hp => ?_⟩
  rw [hpairs_withQ] at hp
  exact spanAt_withQ _ (hts p) (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- **Data passing the checks of the word lemma pass the listed checks** of the shape with some
query list (completeness direction of Lemmas 43.1 and 43.2). -/
theorem exists_listedChecks (hS : M.SlotsRead) (hD : Dt.Matches)
    (ch : AppendChecks Dt.sym Dt.bs Dt.P Dt.E Dt.gens)
    (hg : ∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y,
      (∀ a, SlideWord Dt.P (.letter a) g) ∧ ContextTest Dt.sym Dt.bs Dt.P Dt.E g) :
    ∃ qs, (M.withQ qs).ListedChecksAt (Dt.withQ qs) := by
  obtain ⟨qs, hsp⟩ := M.exists_spanChecks Dt hS hD
  exact ⟨qs, listed_of_appendChecks (hS.withQ qs) (hD.withQ qs) hsp ch hg⟩


end Model

end SymPlGH.Decision.Compile.Bal
