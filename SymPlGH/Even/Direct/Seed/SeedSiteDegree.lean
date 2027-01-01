module

public import SymPlGH.Even.Direct.Seed.SeedFieldedValue
public import SymPlGH.Even.Direct.Seed.SeedProgramValue
public import SymPlGH.Problem.Public.PublicComputedMap
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import SymPlGH.Problem.Fielded.FieldedNonzeroRouting

/-!
# The black darts of a site are half of its degree

Section 14 (a vertex of degree `2m` carries the state of grade `m`), Lemma 14.13.

The darts of the plane map of an input at a site are its edge ends: the dart `2e + 1` of the edge `e` sits at its
left end and the dart `2e` at its right end (`publicBlockFaceHosts_endpoints`), so a site has as many darts as its
degree (`card_hosted_left`, `card_hosted_right`). The rotation at a site keeps the site and changes the face colour,
so half of the darts at a site are black: twice the number of black darts of a site is its degree
(`two_mul_siteBlacks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

/-! ## The darts at a site of a plane input -/

section Darts

variable (G : PlaneInput)

/-- The public block face map has two darts per edge. -/
theorem dartCount_publicBlockFaceMap : (publicBlockFaceMap G).dartCount = 2 * G.val.edges.length := by
  change (G.toOrdinaryInput.val.computedMap _).dartCount = _
  rw [PlanarCounting.Statement.GraphCode.computedMap_dartCount]
  simp [PlaneInput.toOrdinaryInput, GraphCode.toOrdinaryCode]

/-- The edge of a dart is half its index. -/
theorem publicBlockFaceEdge_val (d : Fin (publicBlockFaceMap G).dartCount) :
    (publicBlockFaceEdge G d).val = d.val / 2 := rfl

/-- The dart at the left end of an edge. -/
def leftEndDart (e : Fin G.val.edges.length) : Fin (publicBlockFaceMap G).dartCount :=
  ⟨2 * e.val + 1, by rw [dartCount_publicBlockFaceMap]; omega⟩

/-- The dart at the right end of an edge. -/
def rightEndDart (e : Fin G.val.edges.length) : Fin (publicBlockFaceMap G).dartCount :=
  ⟨2 * e.val, by rw [dartCount_publicBlockFaceMap]; omega⟩

/-- The face host of a dart, by its parity. -/
theorem publicBlockFaceHost_eq_ite (d : Fin (publicBlockFaceMap G).dartCount) :
    publicBlockFaceHost G d = if d.val % 2 = 1 then
      Sum.inl ⟨(G.val.edges.get (publicBlockFaceEdge G d)).1, ((Classical.choose G.property) _).1⟩
    else Sum.inr ⟨(G.val.edges.get (publicBlockFaceEdge G d)).2, ((Classical.choose G.property) _).2⟩ := by
  have h := publicBlockFaceHosts_endpoints G d
  dsimp only at h
  split_ifs at h ⊢ with hd
  · exact (Prod.mk.inj h).1
  · exact (Prod.mk.inj h).1

/-- The edge of the left end dart of an edge is the edge. -/
theorem edge_leftEndDart (e : Fin G.val.edges.length) : publicBlockFaceEdge G (leftEndDart G e) = e := by
  ext; rw [publicBlockFaceEdge_val]; simp [leftEndDart]; omega

/-- The edge of the right end dart of an edge is the edge. -/
theorem edge_rightEndDart (e : Fin G.val.edges.length) : publicBlockFaceEdge G (rightEndDart G e) = e := by
  ext; rw [publicBlockFaceEdge_val]; simp [rightEndDart]

/-- **A left site has as many darts as its degree.** -/
theorem card_hosted_left (i : Fin G.val.leftVertices) :
    (Finset.univ.filter fun d => publicBlockFaceHost G d = Sum.inl i).card = G.val.leftDegree i := by
  unfold GraphCode.leftDegree
  refine Finset.card_bij' (fun d _ => publicBlockFaceEdge G d) (fun e _ => leftEndDart G e) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [publicBlockFaceHost_eq_ite] at hd
    by_cases h : d.val % 2 = 1
    · simp only [h, ↓reduceIte] at hd
      exact congrArg Fin.val (Sum.inl.inj hd)
    · simp only [h, ↓reduceIte] at hd
      exact (Sum.inr_ne_inl hd).elim
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hodd : (leftEndDart G e).val % 2 = 1 := by simp [leftEndDart]
    rw [publicBlockFaceHost_eq_ite]
    simp only [hodd, ↓reduceIte]
    congr 1
    ext
    simp only [edge_leftEndDart]
    exact he
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [publicBlockFaceHost_eq_ite] at hd
    by_cases h : d.val % 2 = 1
    · ext; simp only [leftEndDart, publicBlockFaceEdge_val]; omega
    · simp only [h, ↓reduceIte] at hd
      exact (Sum.inr_ne_inl hd).elim
  · intro e _
    exact edge_leftEndDart G e

/-- **A right site has as many darts as its degree.** -/
theorem card_hosted_right (i : Fin G.val.rightVertices) :
    (Finset.univ.filter fun d => publicBlockFaceHost G d = Sum.inr i).card = G.val.rightDegree i := by
  unfold GraphCode.rightDegree
  refine Finset.card_bij' (fun d _ => publicBlockFaceEdge G d) (fun e _ => rightEndDart G e) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [publicBlockFaceHost_eq_ite] at hd
    by_cases h : d.val % 2 = 1
    · simp only [h, ↓reduceIte] at hd
      exact (Sum.inl_ne_inr hd).elim
    · simp only [h, ↓reduceIte] at hd
      exact congrArg Fin.val (Sum.inr.inj hd)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have heven : ¬ (rightEndDart G e).val % 2 = 1 := by simp [rightEndDart]
    rw [publicBlockFaceHost_eq_ite]
    simp only [heven, ↓reduceIte]
    congr 1
    ext
    simp only [edge_rightEndDart]
    exact he
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [publicBlockFaceHost_eq_ite] at hd
    by_cases h : d.val % 2 = 1
    · simp only [h, ↓reduceIte] at hd
      exact (Sum.inl_ne_inr hd).elim
    · ext; simp only [rightEndDart, publicBlockFaceEdge_val]; omega
  · intro e _
    exact edge_rightEndDart G e

end Darts

/-! ## The black darts of a site -/

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The degree of a site. -/
def seedSiteDegree (x : Input D) : PublicExteriorSite (seedGraph x) → ℕ :=
  Sum.elim (seedGraph x).val.leftDegree (seedGraph x).val.rightDegree

/-- The number of darts hosted by a site is its degree. -/
theorem card_hosted (x : Input D) (v : PublicExteriorSite (seedGraph x)) :
    (Finset.univ.filter fun d => publicBlockFaceHost (seedGraph x) d = v).card = seedSiteDegree x v := by
  rcases v with i | i
  · exact card_hosted_left (seedGraph x) i
  · exact card_hosted_right (seedGraph x) i

/-- The number of site blacks is the number of black darts hosted by the site. -/
theorem length_siteBlacks (x : Input D) (v : PublicExteriorSite (seedGraph x)) :
    (siteBlacks x v).length = (Finset.univ.filter fun d : Fin (board D x).dartCount =>
      publicBlockFaceHost (seedGraph x) d = v ∧ computedCheckerboardBit (board D x) d = true).card := by
  rw [← List.toFinset_card_of_nodup (siteBlacks_nodup x v)]
  refine Finset.card_bij (fun n hn => ⟨n, ((mem_siteBlacks x v n).mp (List.mem_toFinset.mp hn)).1⟩) ?_ ?_ ?_
  · intro n hn
    obtain ⟨h, black, host⟩ := (mem_siteBlacks x v n).mp (List.mem_toFinset.mp hn)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨host, black⟩
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact ⟨d.val, List.mem_toFinset.mpr ((mem_siteBlacks x v d.val).mpr ⟨d.isLt, hd.2, hd.1⟩), rfl⟩

/-- **Twice the number of black darts of a site is its degree** (for Lemma 14.13): the rotation at a
site keeps the site and
changes the face colour, so it exchanges the black and the white darts of the site. -/
theorem two_mul_siteBlacks (x : Input D) (v : PublicExteriorSite (seedGraph x)) :
    2 * (siteBlacks x v).length = seedSiteDegree x v := by
  have well : (board D x).WellFormed :=
    let g := (seedGraph x).toOrdinaryInput
    (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1
  set ρ := (board D x).rotationPermutation well with hρ
  set B : Finset (Fin (board D x).dartCount) := Finset.univ.filter fun d =>
    publicBlockFaceHost (seedGraph x) d = v ∧ computedCheckerboardBit (board D x) d = true with hBdef
  set W : Finset (Fin (board D x).dartCount) := Finset.univ.filter fun d =>
    publicBlockFaceHost (seedGraph x) d = v ∧ ¬ computedCheckerboardBit (board D x) d = true with hWdef
  set H : Finset (Fin (board D x).dartCount) := Finset.univ.filter fun d =>
    publicBlockFaceHost (seedGraph x) d = v with hHdef
  have hB : (siteBlacks x v).length = B.card := length_siteBlacks x v
  have rot : ∀ d, ρ d = (board D x).rotation d := fun _ => rfl
  have toW : ∀ d ∈ B, ρ d ∈ W := by
    intro d hd
    simp only [hBdef, hWdef, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [rot, host_rotation, black_rotation, hd.2]
    exact ⟨hd.1, by decide⟩
  have toB : ∀ d ∈ W, ρ d ∈ B := by
    intro d hd
    simp only [hBdef, hWdef, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [rot, host_rotation, black_rotation]
    exact ⟨hd.1, by simpa using hd.2⟩
  have le1 : B.card ≤ W.card := Finset.card_le_card_of_injOn ρ toW (fun a _ b _ hab => ρ.injective hab)
  have le2 : W.card ≤ B.card := Finset.card_le_card_of_injOn ρ toB (fun a _ b _ hab => ρ.injective hab)
  have split : B.card + W.card = H.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := H)
      (fun d => computedCheckerboardBit (board D x) d = true)]
    simp only [hBdef, hWdef, hHdef, Finset.filter_filter]
  have hH : H.card = seedSiteDegree x v := card_hosted x v
  omega

/-- **The marks of a left site have the grade of twice its black darts** (Section 14, the residue law of the input). -/
theorem siteGrade_left (x : Input D) (i : Fin (seedGraph x).val.leftVertices) :
    ((x.val.val.val.val.leftMarks i).map D.residuePalette.left_grade).sum % D.residuePalette.leftOrder =
      (2 * (siteBlacks x (Sum.inl i)).length) % D.residuePalette.leftOrder := by
  rw [two_mul_siteBlacks]
  exact x.val.val.val.property.1.1 i

/-- **The marks of a right site have the grade of twice its black darts.** -/
theorem siteGrade_right (x : Input D) (i : Fin (seedGraph x).val.rightVertices) :
    ((x.val.val.val.val.rightMarks i).map D.residuePalette.right_grade).sum % D.residuePalette.rightOrder =
      (2 * (siteBlacks x (Sum.inr i)).length) % D.residuePalette.rightOrder := by
  rw [two_mul_siteBlacks]
  exact x.val.val.val.property.1.2 i

/-- **The fields of the marks of a left site have a nonzero product at some colour** (the zero-state test). -/
theorem siteMarks_nonzero_left (x : Input D) (i : Fin (seedGraph x).val.leftVertices) :
    ∃ a : Fin q, ((x.val.val.val.val.leftMarks i).map fun m => D.presentation.leftFields.get m a).prod ≠ 0 := by
  by_contra h
  push Not at h
  exact (fieldedNonzeroConnectedInput_states D.residuePalette x).1 i (funext h)

/-- **The fields of the marks of a right site have a nonzero product at some colour.** -/
theorem siteMarks_nonzero_right (x : Input D) (i : Fin (seedGraph x).val.rightVertices) :
    ∃ a : Fin q, ((x.val.val.val.val.rightMarks i).map fun m => D.presentation.rightFields.get m a).prod ≠ 0 := by
  by_contra h
  push Not at h
  exact (fieldedNonzeroConnectedInput_states D.residuePalette x).2 i (funext h)

end SymPlGH.Record.Direct
