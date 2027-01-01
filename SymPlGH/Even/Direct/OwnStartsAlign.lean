module

public import SymPlGH.Even.Direct.TrackCarriedLeafK
public import SymPlGH.Even.Direct.TypingMarksNode

/-!
# The own starts of a node read off its carried positions and their member reads

See Section 12.

The labels of the starts read off the carried positions of a node are those of the positions paired with the selected
member reads (`map_fst_marksOfData`). From numbers, the positions carried by a leaf of a recipe and their member reads
pair the decorated letter of the key of a letter with an end of that letter (`leafK_zip`); so do the positions of a
recipe, leaf by leaf (`ownerK_zip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Lists -/

section Lists

variable {α β γ : Type}

/-- **The labels of the starts read off carried positions** are those of the positions with selected member reads. -/
theorem map_fst_marksOfData (lab : ℕ × ℕ × Bool → ℕ × ℕ) (own : MemberRead → Bool)
    (C : List ((ℕ × ℕ × Bool) × ℕ)) (M : List MemberRead) :
    (marksOfData lab own C M).map Prod.fst = ((C.zip M).filter fun cm => own cm.2).map fun cm => lab cm.1.1 := by
  unfold marksOfData
  induction C.zip M with
  | nil => rfl
  | cons cm Z ih =>
      by_cases h : own cm.2 = true
      · simp [h, ih]
      · simp [h, ih]

/-- The zip of two concatenations of lists of pointwise equal lengths is the concatenation of the zips. -/
theorem zip_flatMap_of_length (F : γ → List α) (G : γ → List β) :
    ∀ l : List γ, (∀ c ∈ l, (F c).length = (G c).length) →
      (l.flatMap F).zip (l.flatMap G) = l.flatMap fun c => (F c).zip (G c)
  | [], _ => rfl
  | c :: l, h => by
      simp only [List.flatMap_cons]
      rw [List.zip_append (h c List.mem_cons_self),
        zip_flatMap_of_length F G l fun d hd => h d (List.mem_cons_of_mem _ hd)]

end Lists

namespace CutGraph

/-- The leaves with offsets list the leaves. -/
theorem map_fst_withOffs (wc : Recipe → ℕ) : ∀ (es : List Recipe) (o : ℕ), (withOffs wc es o).map Prod.fst = es
  | [], _ => rfl
  | e :: es, o => by simp [withOffs, map_fst_withOffs wc es]

/-- The addresses of the leaves of a recipe are its addresses. -/
theorem flatMap_addresses_leavesOf : ∀ r : Recipe, (leavesOf r).flatMap Expr.addresses = r.addresses
  | .comp f g => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.flatMap_append,
        flatMap_addresses_leavesOf f, flatMap_addresses_leavesOf g]
      rfl
  | .tensor f g => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.flatMap_append,
        flatMap_addresses_leavesOf f, flatMap_addresses_leavesOf g]
      rfl
  | .coupon _ _ _ => by simp [leavesOf]
  | .identity _ => by simp [leavesOf]
  | .cup _ => by simp [leavesOf]
  | .cap _ => by simp [leavesOf]

section Leaf

variable (listOne : ℕ → Bool) (tl : ℕ) (hf : ℕ → Bool) (occK : ℕ → ℕ → ℕ → Option (ℕ × Bool)) (len : ℕ → ℕ)
  (cutsW : ℕ → List ℕ) (lk : ℕ × ℕ → ℕ × Bool × Bool) (Bo : ℕ)

/-- A pair of a carried position and a member read **at a letter**: the decorated letter of the key of the letter,
from its first position, and an end of the letter. -/
def AtLetter (cm : ((ℕ × ℕ × Bool) × ℕ) × MemberRead) : Prop :=
  ∃ x b, cm.2 = MemberRead.at (.own x b) .one ∧ cm.1.1.1 = (lk x).1 ∧ cm.1.1.2.1 = 0

/-- **The positions carried by a leaf from numbers pair the keys of its letters with their ends.** -/
theorem leafK_zip (e : Recipe) (o : ℕ) :
    (leafCarriedK listOne tl hf occK len cutsW lk Bo e o).length =
        (leafReadsK listOne tl hf occK len cutsW Bo e).length ∧
      ∀ cm ∈ (leafCarriedK listOne tl hf occK len cutsW lk Bo e o).zip (leafReadsK listOne tl hf occK len cutsW Bo e),
        AtLetter lk cm := by
  cases e with
  | coupon l s t =>
      unfold leafCarriedK leafReadsK
      by_cases h1 : listOne l = true
      · simp only [h1, ↓reduceIte]
        refine ⟨by split_ifs <;> simp, fun cm hcm => ?_⟩
        split_ifs at hcm <;> simp at hcm <;> rcases hcm with rfl | rfl <;> exact ⟨_, _, rfl, rfl, rfl⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases occK l s t with
        | none => simp
        | some nb =>
            simp only
            refine ⟨by simp, fun cm hcm => ?_⟩
            rw [List.zip_append (by simp), List.zip_map', List.zip_map'] at hcm
            simp only [List.mem_append, List.mem_map] at hcm
            rcases hcm with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩
            · exact ⟨_, _, rfl, rfl, rfl⟩
            · exact ⟨_, _, rfl, rfl, rfl⟩
  | identity _ => simp [leafCarriedK, leafReadsK]
  | cup _ => simp [leafCarriedK, leafReadsK]
  | cap w =>
      simp only [leafCarriedK, leafReadsK]
      rw [flatMap_zipIdx_fst (fun i => [MemberRead.at (.own (w, i) false) .one, MemberRead.at (.own (w, i) true) .one])
        (cutsW w)]
      refine ⟨by simp [List.length_flatMap], fun cm hcm => ?_⟩
      rw [zip_flatMap_of_length
        (fun ci : ℕ × ℕ => [(keyRef (lk (w, ci.1)), o + ci.2), (keyRefT (lk (w, ci.1)), o + ci.2)])
        (fun ci : ℕ × ℕ => [MemberRead.at (.own (w, ci.1) false) .one, MemberRead.at (.own (w, ci.1) true) .one])
        (cutsW w).zipIdx fun c _ => rfl] at hcm
      simp only [List.mem_flatMap, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hcm
      obtain ⟨ci, -, rfl | rfl⟩ := hcm
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl, rfl⟩
  | comp _ _ => simp [leafCarriedK, leafReadsK]
  | tensor _ _ => simp [leafCarriedK, leafReadsK]

/-- **The positions carried by a recipe from numbers, leaf by leaf, pair the keys of its letters with their ends.** -/
theorem ownerK_zip (wc : Recipe → ℕ) (es : List Recipe) (o : ℕ) :
    ((withOffs wc es o).flatMap fun eo => leafCarriedK listOne tl hf occK len cutsW lk Bo eo.1 eo.2).length =
      (es.flatMap (leafReadsK listOne tl hf occK len cutsW Bo)).length ∧
    ∀ cm ∈ ((withOffs wc es o).flatMap fun eo => leafCarriedK listOne tl hf occK len cutsW lk Bo eo.1 eo.2).zip
      (es.flatMap (leafReadsK listOne tl hf occK len cutsW Bo)), AtLetter lk cm := by
  have hes : es.flatMap (leafReadsK listOne tl hf occK len cutsW Bo) =
      (withOffs wc es o).flatMap fun eo => leafReadsK listOne tl hf occK len cutsW Bo eo.1 := by
    conv_lhs => rw [← map_fst_withOffs wc es o]
    rw [List.flatMap_map]
  rw [hes]
  refine ⟨?_, fun cm hcm => ?_⟩
  · simp only [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun eo _ => (leafK_zip listOne tl hf occK len cutsW lk Bo eo.1 eo.2).1
  · rw [zip_flatMap_of_length _ _ _ fun eo _ => (leafK_zip listOne tl hf occK len cutsW lk Bo eo.1 eo.2).1] at hcm
    obtain ⟨eo, -, hcm⟩ := List.mem_flatMap.mp hcm
    exact (leafK_zip listOne tl hf occK len cutsW lk Bo eo.1 eo.2).2 cm hcm

/-- **The member reads of a leaf from numbers are ends of letters of its words.** -/
theorem leafReadsK_letters (e : Recipe) :
    ∀ mr ∈ leafReadsK listOne tl hf occK len cutsW Bo e,
      ∃ x b, mr = MemberRead.at (.own x b) .one ∧ x.1 ∈ e.addresses := by
  intro mr hmr
  cases e with
  | coupon l s t =>
      have has : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hat : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      by_cases h1 : listOne l = true
      · simp only [leafReadsK, h1, ↓reduceIte, List.mem_append] at hmr
        rcases hmr with hm | hm
        · split_ifs at hm
          · rw [List.mem_singleton] at hm
            exact ⟨_, _, hm, has⟩
          · exact absurd hm List.not_mem_nil
        · split_ifs at hm
          · rw [List.mem_singleton] at hm
            exact ⟨_, _, hm, hat⟩
          · exact absurd hm List.not_mem_nil
      · simp only [leafReadsK, h1, Bool.false_eq_true, ↓reduceIte] at hmr
        cases h : occK l s t with
        | none => simp only [h, List.not_mem_nil] at hmr
        | some nb =>
            simp only [h, List.mem_append, List.mem_map] at hmr
            rcases hmr with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩
            · exact ⟨_, _, rfl, has⟩
            · exact ⟨_, _, rfl, hat⟩
  | identity _ => simp [leafReadsK] at hmr
  | cup _ => simp [leafReadsK] at hmr
  | cap w =>
      simp only [leafReadsK, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmr
      obtain ⟨i, -, rfl | rfl⟩ := hmr <;> exact ⟨_, _, rfl, by simp [Expr.addresses]⟩
  | comp _ _ => simp [leafReadsK] at hmr
  | tensor _ _ => simp [leafReadsK] at hmr

/-- **The member reads of a leaf from numbers are distinct**, when its cut letters are. -/
theorem leafReadsK_nodup (e : Recipe) (hcut : ∀ w, e = .cap w → (cutsW w).Nodup) :
    (leafReadsK listOne tl hf occK len cutsW Bo e).Nodup := by
  cases e with
  | coupon l s t =>
      by_cases h1 : listOne l = true
      · simp only [leafReadsK, h1, ↓reduceIte]
        split_ifs <;> simp
      · simp only [leafReadsK, h1, Bool.false_eq_true, ↓reduceIte]
        cases occK l s t with
        | none => exact List.nodup_nil
        | some nb =>
            refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact (((List.nodup_range).filter _).map fun i j h => by simpa using h)
            · exact (((List.nodup_range).filter _).map fun i j h => by simpa using h)
            · intro a ha b hb hab
              obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
              obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
              simp at hab
  | identity _ => simp [leafReadsK]
  | cup _ => simp [leafReadsK]
  | cap w =>
      simp only [leafReadsK]
      refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, (hcut w rfl).pairwise_of_forall_ne fun i _ j _ hij => ?_⟩
      intro a ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;> exact hij h
  | comp _ _ => simp [leafReadsK]
  | tensor _ _ => simp [leafReadsK]

/-- **The member reads of a recipe from numbers, leaf by leaf, are distinct**, when it reads each address once and
the cut letters of its caps are distinct. -/
theorem ownerReadsK_nodup (r : Recipe) (hnd : r.addresses.Nodup)
    (hcut : ∀ w, Expr.cap w ∈ leavesOf r → (cutsW w).Nodup) :
    ((leavesOf r).flatMap (leafReadsK listOne tl hf occK len cutsW Bo)).Nodup := by
  have haddr : ((leavesOf r).flatMap Expr.addresses).Nodup := by rw [flatMap_addresses_leavesOf]; exact hnd
  refine List.nodup_flatMap.mpr ⟨fun e he => leafReadsK_nodup listOne tl hf occK len cutsW Bo e
    fun w hw => hcut w (hw ▸ he), (List.nodup_flatMap.mp haddr).2.imp fun {e e'} hee' => ?_⟩
  intro mr h1 h2
  obtain ⟨x, b, rfl, hx⟩ := leafReadsK_letters listOne tl hf occK len cutsW Bo e _ h1
  obtain ⟨x', b', he', hx'⟩ := leafReadsK_letters listOne tl hf occK len cutsW Bo e' _ h2
  simp only [MemberRead.at.injEq, CEnd.own.injEq] at he'
  obtain ⟨⟨rfl, -⟩, -⟩ := he'
  exact hee' hx hx'

end Leaf

end CutGraph

end SymPlGH.Record.Direct
