module

public import SymPlGH.Paper.Section14RecordEntranceFormsFaces

/-!
# The count of the expressions of the record of `D₀` with forms (Lemma 14.21, Lemma 14.23)

A box, a cup, a closing and a fixed scalar write two nodes, a rotation and a juxtaposition five. So a sector writes at
most `16` nodes, a pair of sectors at most `58`, and the content of a face with `p` pairs at most `63 p`; the faces
have `|E|/2` pairs in all, and the outer face carries `|V| + |E|/2` fixed scalars. So the expressions have at most
`33|G|` nodes (`entranceWithForms_exprNodes_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_len (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    (boxStep banks base₀ R L tag t g r).1.exprs.length = r.exprs.length + 2 := by
  simp [boxStep, Record.pushExprs_length]

theorem cupStep_len (p : ℕ) (r : Record) : (cupStep p r).1.exprs.length = r.exprs.length + 2 := by
  simp [cupStep, Record.pushExprs_length]

theorem closeStep_len (i p : ℕ) (rf : Record × BVForm) :
    (closeStep i p rf).1.exprs.length = rf.1.exprs.length + 2 := by
  simp [closeStep, Record.pushExprs_length]

theorem scalarStep_len (c : ℕ) (rf : Record × BVForm) :
    (scalarStep c rf).1.exprs.length = rf.1.exprs.length + 2 := by
  simp [scalarStep, Record.pushExprs_length]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_len (p k : ℕ) (rf : Record × BVForm) :
    (rotStep ops p k rf).1.exprs.length = rf.1.exprs.length + 5 := by
  simp [rotStep, rotateNodes, Record.pushExprs_length]

theorem juxtStep_len (f₁ : BVForm) (rf : Record × BVForm) :
    (juxtStep banks base₀ ops f₁ rf).1.exprs.length = rf.1.exprs.length + 5 := by
  simp [juxtStep, juxtNodes, Record.pushExprs_length]

theorem scalarsStep_len : ∀ (cs : List ℕ) (rf : Record × BVForm),
    (scalarsStep cs rf).1.exprs.length = rf.1.exprs.length + 2 * cs.length
  | [], rf => rfl
  | c :: cs, rf => by
    have := scalarsStep_len cs (scalarStep c rf)
    unfold scalarsStep at this ⊢
    rw [List.foldl_cons, this, scalarStep_len]
    simp; ring

end Steps

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem sectorStep_len (s : Bool) (key m o k : ℕ) (r : Record) :
    (sectorStep C x wt ops B banks s key m o k r).1.exprs.length ≤ r.exprs.length + 16 := by
  unfold sectorStep
  split_ifs
  · rw [boxStep_len]; omega
  · rw [cupStep_len]; omega
  · rw [rotStep_len, boxStep_len]; omega
  · simp only [closeStep_len, juxtStep_len, boxStep_len, rotStep_len]; omega

theorem dartStep_len (d : Fin (board D x).dartCount) (r : Record) :
    (dartStep C x wt ops B banks d r).1.exprs.length ≤ r.exprs.length + 16 :=
  sectorStep_len C x wt ops B banks _ _ _ _ _ r

theorem pairStep_len (dR dL : Fin (board D x).dartCount) (r : Record) :
    (pairStep C x wt ops B banks dR dL r).1.exprs.length ≤ r.exprs.length + 58 := by
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r) with he
  have le : e.1.exprs.length = r.exprs.length + 7 := by rw [he, rotStep_len, boxStep_len]
  set sR := dartStep C x wt ops B banks dR e.1 with hsR
  have lsR := dartStep_len C x wt ops B banks dR e.1
  set r₁ := rotStep ops (dartKeepDual x dL) 1
    (closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR)) with hr₁
  have lr₁ : r₁.1.exprs.length = sR.1.exprs.length + 12 := by rw [hr₁, rotStep_len, closeStep_len, juxtStep_len]
  have lsL := dartStep_len C x wt ops B banks dL r₁.1
  show (closeStep (dartItems x dR).length (dartKeep x dL)
    (juxtStep banks (bankBase C x wt) ops r₁.2 (dartStep C x wt ops B banks dL r₁.1))).1.exprs.length ≤ _
  rw [closeStep_len, juxtStep_len]
  rw [← hsR] at lsR
  omega

theorem pairsRest_len : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    (pairsRest C x wt ops B banks l rf).1.exprs.length ≤ rf.1.exprs.length + 63 * (l.length / 2)
  | dR :: dL :: l, rf => by
    have h1 := pairsRest_len l (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
    have h2 := pairStep_len C x wt ops B banks dR dL rf.1
    rw [juxtStep_len] at h1
    simp only [pairsRest, List.length_cons]
    have : (l.length + 1 + 1) / 2 = l.length / 2 + 1 := by omega
    rw [this]
    omega
  | [], rf => by simp [pairsRest]
  | [_], rf => by simp [pairsRest]

/-- **The content of a face with `p` pairs writes at most `63 p` nodes.** -/
theorem faceStep_len (d : Fin (board D x).dartCount) (r : Record) :
    (faceStep C x wt ops B banks d r).1.exprs.length ≤ r.exprs.length + 63 * ((faceWalk x d).length / 2) := by
  have he := even_length_faceWalk x d
  have hne := faceWalk_ne_nil d
  rw [← List.length_reverse] at he
  rw [show (faceWalk x d).length = (faceWalk x d).reverse.length from List.length_reverse.symm]
  unfold faceStep
  generalize hw : (faceWalk x d).reverse = w at he ⊢
  have hne' : w ≠ [] := by rw [← hw]; simpa using hne
  match w, he, hne' with
  | [], _, h => exact absurd rfl h
  | [_], h, _ => simp at h
  | dR :: dL :: l, _, _ =>
    have h1 := pairsRest_len C x wt ops B banks l (pairStep C x wt ops B banks dR dL r)
    have h2 := pairStep_len C x wt ops B banks dR dL r
    simp only [List.length_cons]
    have : (l.length + 1 + 1) / 2 = l.length / 2 + 1 := by omega
    rw [this]
    omega

theorem facesStep_len : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (facesStep C x wt ops B banks first ds r).1.exprs.length ≤
      r.exprs.length + 63 * (ds.map fun d => (faceWalk x d).length / 2).sum +
        (if first then 2 * (entranceScalars C x wt).length else 0)
  | first, [], r => by simp [facesStep]
  | first, d :: ds, r => by
    have h1 := faceStep_len C x wt ops B banks d r
    cases first
    · have h2 := facesStep_len false ds (faceStep C x wt ops B banks d r).1
      simp only [facesStep, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] at h2 ⊢
      rw [Nat.mul_add]
      omega
    · have h2 := facesStep_len false ds (scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)).1
      have h3 := scalarsStep_len (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      simp only [facesStep, if_true, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] at h2 ⊢
      rw [Nat.mul_add]
      omega

theorem sum_half_le : ∀ l : List ℕ, 2 * (l.map fun a => a / 2).sum ≤ l.sum
  | [] => le_rfl
  | a :: l => by
    have := sum_half_le l
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The expressions of the record of `D₀` with forms have at most `33|G|` nodes.** -/
theorem entranceWithForms_exprNodes_le : (entranceWithForms C x wt ops B banks).exprNodes ≤ 33 * gsize D x := by
  have h := facesStep_len C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  have hb : (entranceBase C x wt K banks).exprs.length = 0 := rfl
  have hsc := length_entranceScalars C x wt
  have hw : ((faceStarts x).flatMap (faceWalk x)).length ≤ edges D x :=
    length_le_of_unshaded x _ (nodup_flatten_faceWalks x) fun d hd => unshaded_of_mem_walks x hd
  have hs := sum_half_le ((faceStarts x).map fun d => (faceWalk x d).length)
  rw [List.map_map, List.length_flatMap] at *
  simp only [Function.comp_def] at hs
  simp only [if_true] at h
  unfold Record.exprNodes gsize
  have e : (entranceWithForms C x wt ops B banks).exprs.length =
      (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.exprs.length := rfl
  rw [e]
  omega

end Instance

end SymPlGH.Paper.Section14Record
