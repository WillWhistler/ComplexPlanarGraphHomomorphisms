module

public import SymPlGH.Algorithm.Bands.CodedPieces

/-!
# Folds of piece operations, piece by piece

See Lemma 14.34. A fold over a list of points
of an operation on coded pieces is the fold over each piece alone (`foldl_flatMap_eq`); the refinement is such a fold
(`refineAll_eq`). From one piece every part lies inside it, in its domain and its image (`DomSub`, `ImgSub`), and the
parts have disjoint domains and images (`DomDisj`, `ImgDisj`). A point lies in the domain or the image of at most one
part, so each point adds a bounded number of parts (`foldl_cutOutIv_facts`, `foldl_splitAt_facts`,
`foldl_refStep_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-! ## Folds piece by piece -/

/-- **A fold of an operation on a list is the fold on each entry alone.** -/
theorem foldl_flatMap_eq {α β : Type} (f : β → α → List α) : ∀ (zs : List β) (ps : List α),
    zs.foldl (fun acc z => acc.flatMap (f z)) ps = ps.flatMap fun q => zs.foldl (fun acc z => acc.flatMap (f z)) [q]
  | [], ps => by simp
  | z :: zs, ps => by
      simp only [List.foldl_cons, List.flatMap_singleton]
      rw [foldl_flatMap_eq f zs (ps.flatMap (f z)), List.flatMap_assoc]
      congr 1
      funext q
      exact (foldl_flatMap_eq f zs (f z q)).symm

/-- One step of the refinement on a piece: its domain cut at the point, then each part cut where its image crosses
it. -/
def refStep (z : ℕ) (q : CPiece B) : List (CPiece B) := (cutDomAt z q).flatMap (cutImgAt z)

/-- **The refinement is a fold of its step.** -/
theorem refineAll_eq : ∀ (zs : List ℕ) (ps : List (CPiece B)),
    refineAll zs ps = zs.foldl (fun acc z => acc.flatMap (refStep z)) ps
  | [], _ => rfl
  | z :: zs, ps => by
      rw [refineAll_cons, List.foldl_cons, List.flatMap_assoc]
      exact refineAll_eq zs _

/-! ## Counting parts -/

/-- If `f` returns at most one element on each entry, then `l.flatMap f` is no longer than `l`. -/
theorem length_flatMap_le_one {α β : Type} (f : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ 1) → (l.flatMap f).length ≤ l.length
  | [], _ => by simp
  | a :: l, h => by
      have h1 := h a List.mem_cons_self
      have h2 := length_flatMap_le_one f l fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- **An operation giving at most one part, or at most `1 + k` parts at a hit**, on a list whose entries are hit at
most once, gives at most `k` more parts in all. -/
theorem length_flatMap_le_hit {α β : Type} (f : α → List β) (P : α → Prop) (k : ℕ)
    (hf : ∀ a, (f a).length ≤ 1 ∨ (P a ∧ (f a).length ≤ 1 + k)) :
    ∀ (l : List α), l.Pairwise (fun a b => ¬ (P a ∧ P b)) → (l.flatMap f).length ≤ l.length + k
  | [], _ => by simp
  | a :: l, h => by
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rcases hf a with h1 | ⟨hP, h1⟩
      · have := length_flatMap_le_hit f P k hf l hl
        omega
      · have : (l.flatMap f).length ≤ l.length := length_flatMap_le_one f l fun b hb => by
          rcases hf b with h2 | ⟨hPb, -⟩
          · exact h2
          · exact absurd ⟨hP, hPb⟩ (ha b hb)
        omega

/-- **The facts of a fold kept by each step**, the length growing by at most `k` per point. -/
theorem foldl_inv {α β : Type} (f : β → α → List α) (Inv : List α → Prop) (k : ℕ) (zs : List β)
    (hstep : ∀ z ∈ zs, ∀ acc, Inv acc → Inv (acc.flatMap (f z)) ∧ (acc.flatMap (f z)).length ≤ acc.length + k) :
    ∀ (ws : List β), (∀ z ∈ ws, z ∈ zs) → ∀ acc, Inv acc →
      Inv (ws.foldl (fun acc z => acc.flatMap (f z)) acc) ∧
        (ws.foldl (fun acc z => acc.flatMap (f z)) acc).length ≤ acc.length + k * ws.length
  | [], _, acc, h => ⟨h, by simp⟩
  | z :: ws, hws, acc, h => by
      obtain ⟨h1, h2⟩ := hstep z (hws z List.mem_cons_self) acc h
      obtain ⟨h3, h4⟩ := foldl_inv f Inv k zs hstep ws (fun y hy => hws y (List.mem_cons_of_mem _ hy)) _ h1
      rw [List.foldl_cons]
      refine ⟨h3, ?_⟩
      simp only [List.length_cons]
      have : k * (ws.length + 1) = k * ws.length + k := Nat.mul_succ k ws.length
      omega

/-! ## Parts inside a piece -/

/-- The image of a coded piece, as an interval `(start, length)`. -/
abbrev cimg (q : CPiece B) : ℕ × ℕ := (q.1.2.1, q.1.2.2.1)

/-- **A piece inside another in its domain.** -/
def DomSub (a q : CPiece B) : Prop := q.1.1 ≤ a.1.1 ∧ a.1.1 + a.1.2.2.1 ≤ q.1.1 + q.1.2.2.1

/-- **A piece inside another in its image.** -/
def ImgSub (a q : CPiece B) : Prop := q.1.2.1 ≤ a.1.2.1 ∧ a.1.2.1 + a.1.2.2.1 ≤ q.1.2.1 + q.1.2.2.1

/-- Pieces with pairwise disjoint domains. -/
def DomDisj (ps : List (CPiece B)) : Prop := ps.Pairwise fun a b => ∀ y, ¬ (InIv y (cdom a) ∧ InIv y (cdom b))

/-- Pieces with pairwise disjoint images. -/
def ImgDisj (ps : List (CPiece B)) : Prop := ps.Pairwise fun a b => ∀ y, ¬ (InIv y (cimg a) ∧ InIv y (cimg b))

/-- A point lies in the image interval of a coded piece exactly when it lies between its image
    start and image end. -/
theorem inIv_cimg {y : ℕ} {q : CPiece B} : InIv y (cimg q) ↔ q.1.2.1 ≤ y ∧ y < q.1.2.1 + q.1.2.2.1 := Iff.rfl

/-- Inclusion of piece domains is transitive. -/
theorem DomSub.trans {a b q : CPiece B} (h₁ : DomSub a b) (h₂ : DomSub b q) : DomSub a q := by
  obtain ⟨h1, h2⟩ := h₁
  obtain ⟨h3, h4⟩ := h₂
  exact ⟨by omega, by omega⟩

/-- Inclusion of piece images is transitive. -/
theorem ImgSub.trans {a b q : CPiece B} (h₁ : ImgSub a b) (h₂ : ImgSub b q) : ImgSub a q := by
  obtain ⟨h1, h2⟩ := h₁
  obtain ⟨h3, h4⟩ := h₂
  exact ⟨by omega, by omega⟩

/-- Replacing each piece of a domain-disjoint list by domain-disjoint subpieces keeps the list
    domain-disjoint. -/
theorem domDisj_flatMap {f : CPiece B → List (CPiece B)} {ps : List (CPiece B)} (h : DomDisj ps)
    (hsub : ∀ a ∈ ps, ∀ b ∈ f a, DomSub b a) (hdisj : ∀ a ∈ ps, DomDisj (f a)) : DomDisj (ps.flatMap f) := by
  refine List.pairwise_flatMap.mpr ⟨hdisj, h.imp_of_mem fun {a b} ha hb hab => ?_⟩
  intro a' ha' b' hb' y ⟨h1, h2⟩
  obtain ⟨s1, s1'⟩ := hsub a ha a' ha'
  obtain ⟨s2, s2'⟩ := hsub b hb b' hb'
  rw [inIv_cdom] at h1 h2
  exact hab y ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, inIv_cdom.mpr ⟨by omega, by omega⟩⟩

/-- Replacing each piece of an image-disjoint list by image-disjoint subpieces keeps the list
    image-disjoint. -/
theorem imgDisj_flatMap {f : CPiece B → List (CPiece B)} {ps : List (CPiece B)} (h : ImgDisj ps)
    (hsub : ∀ a ∈ ps, ∀ b ∈ f a, ImgSub b a) (hdisj : ∀ a ∈ ps, ImgDisj (f a)) : ImgDisj (ps.flatMap f) := by
  refine List.pairwise_flatMap.mpr ⟨hdisj, h.imp_of_mem fun {a b} ha hb hab => ?_⟩
  intro a' ha' b' hb' y ⟨h1, h2⟩
  obtain ⟨s1, s1'⟩ := hsub a ha a' ha'
  obtain ⟨s2, s2'⟩ := hsub b hb b' hb'
  rw [inIv_cimg] at h1 h2
  exact hab y ⟨inIv_cimg.mpr ⟨by omega, by omega⟩, inIv_cimg.mpr ⟨by omega, by omega⟩⟩

/-! ## The parts of the operations -/

/-- Cutting an interval out of a piece gives at most one part, or at most two parts when the
    interval starts inside the domain of the piece. -/
theorem cutOutIv_hit (dv : ℕ × ℕ) (q : CPiece B) :
    (cutOutIv dv q).length ≤ 1 ∨ (InIv dv.1 (cdom q) ∧ (cutOutIv dv q).length ≤ 1 + 1) := by
  unfold cutOutIv
  by_cases h : dv.1 + dv.2 ≤ q.1.1 ∨ q.1.1 + q.1.2.2.1 ≤ dv.1 ∨ dv.2 = 0
  · left; simp [h]
  · rw [ite_eq_right h]
    by_cases h1 : q.1.1 < dv.1 <;> by_cases h2 : dv.1 + dv.2 < q.1.1 + q.1.2.2.1
    · right
      refine ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, by simp [h1, h2]⟩
    all_goals left; simp [h1, h2]

/-- The parts left after cutting an interval out of a piece are disjoint subpieces with its code. -/
theorem cutOutIv_parts (dv : ℕ × ℕ) (q : CPiece B) :
    (∀ b ∈ cutOutIv dv q, DomSub b q ∧ ImgSub b q ∧ b.2 = q.2) ∧ DomDisj (cutOutIv dv q) := by
  unfold cutOutIv DomDisj
  by_cases h : dv.1 + dv.2 ≤ q.1.1 ∨ q.1.1 + q.1.2.2.1 ≤ dv.1 ∨ dv.2 = 0
  · rw [ite_eq_left h]
    exact ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, rfl⟩,
      List.pairwise_singleton _ _⟩
  · rw [ite_eq_right h]
    refine ⟨fun b hb => ?_, ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · split_ifs at hb with h1
        · rw [List.mem_singleton.mp hb]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [partBefore] <;> (try split_ifs) <;> omega
        · exact absurd hb List.not_mem_nil
      · split_ifs at hb with h2
        · rw [List.mem_singleton.mp hb]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [partFrom] <;> (try split_ifs) <;> omega
        · exact absurd hb List.not_mem_nil
    · refine List.pairwise_append.mpr ⟨?_, ?_, fun a ha b hb y ⟨h1, h2⟩ => ?_⟩
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs at ha with hc1
        · split_ifs at hb with hc2
          · rw [List.mem_singleton.mp ha] at h1
            rw [List.mem_singleton.mp hb] at h2
            simp only [InIv, partBefore, partFrom] at h1 h2
            omega
          · exact absurd hb List.not_mem_nil
        · exact absurd ha List.not_mem_nil

/-- Splitting a piece at `z` gives at most one part, unless `z` lies inside the piece. -/
theorem splitAt_hit (z : ℕ) (c : B) (q : CPiece B) :
    (splitAt z c q).length ≤ 1 ∨ (InIv z (cdom q) ∧ (splitAt z c q).length ≤ 1 + 2) := by
  unfold splitAt
  by_cases h : q.1.1 ≤ z ∧ z < q.1.1 + q.1.2.2.1
  · right
    refine ⟨h, ?_⟩
    rw [ite_eq_left h]
    split_ifs <;> simp
  · left
    rw [ite_eq_right h]
    simp

/-- The parts of a piece split at `z` are disjoint subpieces carrying its code or the new code. -/
theorem splitAt_parts (z : ℕ) (c : B) (q : CPiece B) :
    (∀ b ∈ splitAt z c q, DomSub b q ∧ ImgSub b q ∧ (b.2 = q.2 ∨ b.2 = c)) ∧ DomDisj (splitAt z c q) := by
  unfold splitAt DomDisj
  by_cases h : q.1.1 ≤ z ∧ z < q.1.1 + q.1.2.2.1
  · rw [ite_eq_left h]
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | hb) | hb
      · split_ifs at hb with h1
        · rw [List.mem_singleton.mp hb]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl rfl⟩ <;> dsimp only [splitLeft] <;> (try split_ifs) <;> omega
        · exact absurd hb List.not_mem_nil
      · subst hb
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr rfl⟩ <;> dsimp only [splitMid, pieceAt] <;> (try rw [ite_eq_left h]) <;>
          (try simp only [Option.getD_some]) <;> (try split_ifs) <;> omega
      · split_ifs at hb with h2
        · rw [List.mem_singleton.mp hb]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl rfl⟩ <;> dsimp only [splitRight] <;> (try split_ifs) <;> omega
        · exact absurd hb List.not_mem_nil
    · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨by split_ifs <;> simp, by simp,
        fun a ha b hb y ⟨h1, h2⟩ => ?_⟩, by split_ifs <;> simp, fun a ha b hb y ⟨h1, h2⟩ => ?_⟩
      · split_ifs at ha with hc1
        · rw [List.mem_singleton.mp ha] at h1
          rw [List.mem_singleton.mp hb] at h2
          simp only [InIv, splitLeft, splitMid] at h1 h2
          omega
        · exact absurd ha List.not_mem_nil
      · split_ifs at hb with hc2
        · rw [List.mem_singleton.mp hb] at h2
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | ha
          · split_ifs at ha with hc1
            · rw [List.mem_singleton.mp ha] at h1
              simp only [InIv, splitLeft, splitRight] at h1 h2
              omega
            · exact absurd ha List.not_mem_nil
          · subst ha
            simp only [InIv, splitMid, splitRight] at h1 h2
            omega
        · exact absurd hb List.not_mem_nil
  · rw [ite_eq_right h]
    exact ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, Or.inl rfl⟩,
      List.pairwise_singleton _ _⟩

/-- Cutting the domain of a piece at `z` gives at most one part, unless `z` lies inside the domain. -/
theorem cutDomAt_hit (z : ℕ) (q : CPiece B) :
    (cutDomAt z q).length ≤ 1 ∨ (InIv z (cdom q) ∧ (cutDomAt z q).length ≤ 1 + 1) := by
  unfold cutDomAt
  by_cases h : q.1.1 < z ∧ z < q.1.1 + q.1.2.2.1
  · right
    exact ⟨⟨h.1.le, h.2⟩, by rw [ite_eq_left h]; simp⟩
  · left
    rw [ite_eq_right h]
    simp

/-- The parts of a piece cut in its domain at `z` are disjoint subpieces with its code. -/
theorem cutDomAt_parts (z : ℕ) (q : CPiece B) :
    (∀ b ∈ cutDomAt z q, DomSub b q ∧ ImgSub b q ∧ b.2 = q.2) ∧ DomDisj (cutDomAt z q) ∧
      ImgDisj (cutDomAt z q) := by
  unfold cutDomAt DomDisj ImgDisj
  by_cases h : q.1.1 < z ∧ z < q.1.1 + q.1.2.2.1
  · rw [ite_eq_left h]
    refine ⟨fun b hb => ?_, ?_, ?_⟩
    · rcases List.mem_pair.mp hb with rfl | rfl
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [partBefore] <;> (try split_ifs) <;> omega
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [partFrom] <;> (try split_ifs) <;> omega
    · refine List.pairwise_pair.mpr fun y hy => ?_
      simp only [InIv, partBefore, partFrom] at hy
      omega
    · refine List.pairwise_pair.mpr fun y hy => ?_
      simp only [InIv, partBefore, partFrom] at hy
      split_ifs at hy <;> omega
  · rw [ite_eq_right h]
    exact ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, rfl⟩,
      List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩

/-- Cutting the image of a piece at `z` gives at most one part, unless `z` lies inside the image. -/
theorem cutImgAt_hit (z : ℕ) (q : CPiece B) :
    (cutImgAt z q).length ≤ 1 ∨ (InIv z (cimg q) ∧ (cutImgAt z q).length ≤ 1 + 1) := by
  unfold cutImgAt
  by_cases h : q.1.2.1 < z ∧ z < q.1.2.1 + q.1.2.2.1
  · right
    refine ⟨⟨h.1.le, h.2⟩, ?_⟩
    rw [ite_eq_left h]
    rcases cutDomAt_hit (imgSplitPoint z q) q with h1 | ⟨-, h1⟩ <;> omega
  · left
    rw [ite_eq_right h]
    simp

/-- The parts of a piece cut in its image at `z` are disjoint subpieces with its code. -/
theorem cutImgAt_parts (z : ℕ) (q : CPiece B) :
    (∀ b ∈ cutImgAt z q, DomSub b q ∧ ImgSub b q ∧ b.2 = q.2) ∧ DomDisj (cutImgAt z q) ∧
      ImgDisj (cutImgAt z q) := by
  unfold cutImgAt
  by_cases h : q.1.2.1 < z ∧ z < q.1.2.1 + q.1.2.2.1
  · rw [ite_eq_left h]
    exact cutDomAt_parts _ q
  · rw [ite_eq_right h]
    exact ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, rfl⟩,
      List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩

/-! ## The folds from one piece -/

/-- The facts of the parts of a piece after a fold: inside it, with codes from a list, disjoint domains. -/
def PartsOf (q : CPiece B) (cs : List B) (ps : List (CPiece B)) : Prop :=
  (∀ b ∈ ps, DomSub b q ∧ ImgSub b q ∧ (b.2 = q.2 ∨ b.2 ∈ cs)) ∧ DomDisj ps

/-- A piece is the decomposition of itself into one part. -/
theorem partsOf_single (q : CPiece B) (cs : List B) : PartsOf q cs [q] :=
  ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, Or.inl rfl⟩,
    List.pairwise_singleton _ _⟩

/-- In a domain-disjoint list no two pieces contain the same point in their domains. -/
theorem pairwise_hit_of_domDisj {ps : List (CPiece B)} (h : DomDisj ps) (x : ℕ) :
    ps.Pairwise fun a b => ¬ (InIv x (cdom a) ∧ InIv x (cdom b)) :=
  h.imp fun hab hx => hab x hx

/-- In an image-disjoint list no two pieces contain the same point in their images. -/
theorem pairwise_hit_of_imgDisj {ps : List (CPiece B)} (h : ImgDisj ps) (x : ℕ) :
    ps.Pairwise fun a b => ¬ (InIv x (cimg a) ∧ InIv x (cimg b)) :=
  h.imp fun hab hx => hab x hx

/-- **The removal of intervals from one piece**: parts inside it with its code, at most one more per interval. -/
theorem foldl_cutOutIv_facts (q : CPiece B) (ds : List (ℕ × ℕ)) :
    PartsOf q [] (ds.foldl (fun acc dv => acc.flatMap (cutOutIv dv)) [q]) ∧
      (ds.foldl (fun acc dv => acc.flatMap (cutOutIv dv)) [q]).length ≤ 1 + ds.length := by
  have h := foldl_inv cutOutIv (PartsOf q []) 1 ds (fun dv _ acc hacc => ⟨⟨fun b hb => ?_,
      domDisj_flatMap hacc.2 (fun a _ b hb => ((cutOutIv_parts dv a).1 b hb).1)
        (fun a _ => (cutOutIv_parts dv a).2)⟩,
      length_flatMap_le_hit _ _ 1 (cutOutIv_hit dv) acc (pairwise_hit_of_domDisj hacc.2 dv.1)⟩)
    ds (fun _ h => h) [q] (partsOf_single q [])
  · obtain ⟨h1, h2⟩ := h
    simp only [List.length_singleton, one_mul] at h2
    exact ⟨h1, by omega⟩
  · obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨s1, s2, s3⟩ := (cutOutIv_parts dv a).1 b hb'
    obtain ⟨t1, t2, t3⟩ := hacc.1 a ha
    exact ⟨s1.trans t1, s2.trans t2, by rw [s3]; exact t3⟩

/-- **The codes set at points of one piece**: parts inside it, with its code or a code of the list, at most two more
per point. -/
theorem foldl_splitAt_facts (q : CPiece B) (zs : List (ℕ × B)) :
    PartsOf q (zs.map Prod.snd) (zs.foldl (fun acc zc => acc.flatMap (splitAt zc.1 zc.2)) [q]) ∧
      (zs.foldl (fun acc zc => acc.flatMap (splitAt zc.1 zc.2)) [q]).length ≤ 1 + 2 * zs.length := by
  have h := foldl_inv (fun zc : ℕ × B => splitAt zc.1 zc.2) (PartsOf q (zs.map Prod.snd)) 2 zs
    (fun zc hzc acc hacc => ⟨⟨fun b hb => ?_,
      domDisj_flatMap hacc.2 (fun a _ b hb => ((splitAt_parts zc.1 zc.2 a).1 b hb).1)
        (fun a _ => (splitAt_parts zc.1 zc.2 a).2)⟩,
      length_flatMap_le_hit _ _ 2 (splitAt_hit zc.1 zc.2) acc (pairwise_hit_of_domDisj hacc.2 zc.1)⟩)
    zs (fun _ h => h) [q] (partsOf_single q _)
  · obtain ⟨h1, h2⟩ := h
    simp only [List.length_singleton] at h2
    exact ⟨h1, by omega⟩
  · obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨s1, s2, s3⟩ := (splitAt_parts zc.1 zc.2 a).1 b hb'
    obtain ⟨t1, t2, t3⟩ := hacc.1 a ha
    refine ⟨s1.trans t1, s2.trans t2, ?_⟩
    rcases s3 with s3 | s3
    · rw [s3]; exact t3
    · exact Or.inr (by rw [s3]; exact List.mem_map.mpr ⟨zc, hzc, rfl⟩)

/-- The facts of the parts of a piece after refinements: inside it with its code, disjoint domains and images. -/
def RefParts (q : CPiece B) (ps : List (CPiece B)) : Prop :=
  (∀ b ∈ ps, DomSub b q ∧ ImgSub b q ∧ b.2 = q.2) ∧ DomDisj ps ∧ ImgDisj ps

/-- **The refinement of one piece**: parts inside it with its code, at most two more per point. -/
theorem foldl_refStep_facts (q : CPiece B) (zs : List ℕ) :
    RefParts q (zs.foldl (fun acc z => acc.flatMap (refStep z)) [q]) ∧
      (zs.foldl (fun acc z => acc.flatMap (refStep z)) [q]).length ≤ 1 + 2 * zs.length := by
  have hstep : ∀ z ∈ zs, ∀ acc, RefParts q acc → RefParts q (acc.flatMap (refStep z)) ∧
      (acc.flatMap (refStep z)).length ≤ acc.length + 2 := by
    intro z _ acc hacc
    -- the domain cut
    have hA : RefParts q (acc.flatMap (cutDomAt z)) := by
      refine ⟨fun b hb => ?_, domDisj_flatMap hacc.2.1 (fun a _ b hb => ((cutDomAt_parts z a).1 b hb).1)
        (fun a _ => (cutDomAt_parts z a).2.1), imgDisj_flatMap hacc.2.2
          (fun a _ b hb => ((cutDomAt_parts z a).1 b hb).2.1) (fun a _ => (cutDomAt_parts z a).2.2)⟩
      obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨s1, s2, s3⟩ := (cutDomAt_parts z a).1 b hb'
      obtain ⟨t1, t2, t3⟩ := hacc.1 a ha
      exact ⟨s1.trans t1, s2.trans t2, s3.trans t3⟩
    have lA := length_flatMap_le_hit _ _ 1 (cutDomAt_hit z) acc (pairwise_hit_of_domDisj hacc.2.1 z)
    -- the image cut
    have hB : RefParts q ((acc.flatMap (cutDomAt z)).flatMap (cutImgAt z)) := by
      refine ⟨fun b hb => ?_, domDisj_flatMap hA.2.1 (fun a _ b hb => ((cutImgAt_parts z a).1 b hb).1)
        (fun a _ => (cutImgAt_parts z a).2.1), imgDisj_flatMap hA.2.2
          (fun a _ b hb => ((cutImgAt_parts z a).1 b hb).2.1) (fun a _ => (cutImgAt_parts z a).2.2)⟩
      obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨s1, s2, s3⟩ := (cutImgAt_parts z a).1 b hb'
      obtain ⟨t1, t2, t3⟩ := hA.1 a ha
      exact ⟨s1.trans t1, s2.trans t2, s3.trans t3⟩
    have lB := length_flatMap_le_hit _ _ 1 (cutImgAt_hit z) _ (pairwise_hit_of_imgDisj hA.2.2 z)
    have e : acc.flatMap (refStep z) = (acc.flatMap (cutDomAt z)).flatMap (cutImgAt z) := by
      unfold refStep
      rw [List.flatMap_assoc]
    rw [e]
    exact ⟨hB, by omega⟩
  obtain ⟨h1, h2⟩ := foldl_inv refStep (RefParts q) 2 zs hstep zs (fun _ h => h) [q]
    ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, rfl⟩,
      List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩
  simp only [List.length_singleton] at h2
  exact ⟨h1, by omega⟩

end SymPlGH.Algorithm.Bands
