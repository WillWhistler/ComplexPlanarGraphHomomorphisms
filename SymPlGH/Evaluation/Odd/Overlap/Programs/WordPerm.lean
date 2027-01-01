module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Overlap.Programs.KoszulLists

/-!
# Graded permutations of a word of sites carried to increasing positions

Theorem 15.22 (both products are carried to the order of the word by graded
permutations).

The sites of a word are labelled by positions `l` (a list of distinct natural numbers, the type of
the site at position `p` being `Wf p`). `atPos l U y p` reads the site at position `p` of a
coordinate `y`. A word labelled by `l` is carried to increasing positions by a composite of graded
exchanges of adjacent sites (`exists_sortPerm`): plane wires from the bottom order `l` to the top
order, each crossing of two wires weighted by the product of their parity bits, so that the sign is
the Koszul sign `kz` of the parities read in the order `l`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WordPerm

open Moves Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A site of some type with a matrix unit. -/
abbrev SiteAt (S : SiteAlphabet) := Σ t : Fin S.types, SiteIdx S t

/-- **The site at a position** of a coordinate of a word labelled by the positions `l`. -/
def atPos : (l : List ℕ) → (U : List (Fin S.types)) → WordSiteIdx S U → ℕ → Option (SiteAt S)
  | x :: l, t :: U, y, p => if p = x then some ⟨t, y.1⟩ else atPos l U y.2 p
  | _, _, _, _ => none

/-- The parity of a site read at a position (zero where there is none). -/
def parF : Option (SiteAt S) → ZMod 2
  | some e => siteParity S e.2
  | none => 0

/-- The placement of `t :: U` at positions `x :: l` sends `x` to the point of `t` at the head index
    and other positions to the placement of `U` at `l`. -/
theorem atPos_cons (x : ℕ) (l : List ℕ) (t : Fin S.types) (U : List (Fin S.types))
    (y : WordSiteIdx S (t :: U)) (p : ℕ) :
    atPos (x :: l) (t :: U) y p = if p = x then some ⟨t, y.1⟩ else atPos l U y.2 p := rfl

/-- The site at a position outside the list is absent. -/
theorem atPos_not_mem : ∀ (l : List ℕ) (U : List (Fin S.types)) (y : WordSiteIdx S U) (p : ℕ),
    p ∉ l → atPos l U y p = none
  | [], _, _, _, _ => by cases ‹List (Fin S.types)› <;> rfl
  | x :: l, [], _, _, _ => rfl
  | x :: l, t :: U, y, p, hp => by
    have h1 : p ≠ x := fun h => hp (by simp [h])
    rw [atPos_cons, atPos_not_mem l U y.2 p (fun h => hp (List.mem_cons_of_mem _ h))]
    simp [h1]

/-- **Positions determine coordinates.** -/
theorem atPos_injective : ∀ (l : List ℕ) (U : List (Fin S.types)), l.Nodup → l.length = U.length →
    ∀ y y' : WordSiteIdx S U, atPos l U y = atPos l U y' → y = y'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], _, h, _, _, _ => absurd h (by simp)
  | x :: l, t :: U, nd, hlen, y, y', h => by
    have hx : x ∉ l := (List.nodup_cons.mp nd).1
    have h1 : y.1 = y'.1 := by
      have := congrFun h x
      simpa [atPos_cons] using this
    have h2 : y.2 = y'.2 := by
      refine atPos_injective l U (List.nodup_cons.mp nd).2 (by simpa using hlen) y.2 y'.2 ?_
      funext p
      by_cases hp : p = x
      · subst hp
        rw [atPos_not_mem l U _ _ hx, atPos_not_mem l U _ _ hx]
      · have := congrFun h p
        simpa [atPos_cons, hp] using this
    exact Prod.ext h1 h2

variable {conj : L.K →+* L.K} (P : ActualCollection L S conj) (Wf : ℕ → Fin S.types)

/-- The Koszul exponent of inserting the position `x` into the positions `ls`: the products of
parities over the positions of `ls` below `x`. -/
def insExp (φ : ℕ → Option (SiteAt S)) (x : ℕ) (ls : List ℕ) : ZMod 2 :=
  (ls.map fun c => if c < x then parF (φ x) * parF (φ c) else 0).sum

/-- If the head position `b` is before `x`, the insertion exponent of `x` into `b :: ls` is `parF
    (φ x) * parF (φ b)` plus the insertion exponent into `ls`. -/
theorem insExp_cons_lt (φ : ℕ → Option (SiteAt S)) {x b : ℕ} (ls : List ℕ) (h : b < x) :
    insExp φ x (b :: ls) = parF (φ x) * parF (φ b) + insExp φ x ls := by
  simp [insExp, h]

/-- The insertion exponent depends only on the sites at the positions involved. -/
theorem insExp_congr (φ ψ : ℕ → Option (SiteAt S)) (x : ℕ) (ls : List ℕ)
    (h : ∀ c ∈ x :: ls, φ c = ψ c) : insExp φ x ls = insExp ψ x ls := by
  unfold insExp
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [h x List.mem_cons_self, h c (List.mem_cons_of_mem _ hc)]

/-- **Inserting one site among increasing positions** by graded exchanges with the sites below it. -/
theorem exists_ins (x : ℕ) : ∀ (ls : List ℕ), ls.Pairwise (· < ·) → x ∉ ls →
    ∃ M : List ℕ, M.Pairwise (· < ·) ∧ M.Perm (x :: ls) ∧
    ∃ (f : WordSiteIdx S ((x :: ls).map Wf) → WordSiteIdx S (M.map Wf))
      (s : WordSiteIdx S ((x :: ls).map Wf) → L.K),
      (signedPerm f s : SiteTensor L S _ _) ∈ P.actual ((x :: ls).map Wf) (M.map Wf) ∧
      (∀ y, atPos M _ (f y) = atPos (x :: ls) _ y) ∧
      ∀ y, s y = sgn L.K (insExp (atPos (x :: ls) _ y) x ls)
  | [], _, _ => ⟨[x], by simp, List.Perm.refl _, id, fun _ => 1, by
      rw [← one_eq_signedPerm]; exact P.id_mem _, fun _ => rfl, fun _ => by simp [insExp, sgn]⟩
  | b :: ls, hs, hx => by
    have hb : ∀ c ∈ ls, b < c := (List.pairwise_cons.mp hs).1
    have hxb : x ≠ b := fun h => hx (h ▸ List.mem_cons_self)
    by_cases hlt : x < b
    · refine ⟨x :: b :: ls, List.Pairwise.cons ?_ hs, List.Perm.refl _, id, fun _ => 1, by
        rw [← one_eq_signedPerm]; exact P.id_mem _, fun _ => rfl, fun y => ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hlt
        · exact hlt.trans (hb c hc)
      · have : insExp (atPos (x :: b :: ls) _ y) x (b :: ls) = 0 := by
          unfold insExp
          apply List.sum_eq_zero
          intro e he
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
          have : ¬ c < x := by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact Nat.lt_asymm hlt
            · exact Nat.lt_asymm (hlt.trans (hb c hc))
          simp [this]
        rw [this]; simp [sgn]
    · have hbx : b < x := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hxb)
      obtain ⟨M, hMs, hMp, f, s, hmem, hat, hsgn⟩ :=
        exists_ins x ls (List.pairwise_cons.mp hs).2 (fun h => hx (List.mem_cons_of_mem _ h))
      refine ⟨b :: M, List.Pairwise.cons ?_ hMs, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp (hMp.subset hc) with rfl | hc
        · exact hbx
        · exact hb c hc
      · exact (List.Perm.cons b hMp).trans (List.Perm.swap x b ls)
      refine ⟨fun y => (y.2.1, f (y.1, y.2.2)),
        fun y => s (y.1, y.2.2) * sgn L.K (siteParity S y.1 * siteParity S y.2.1), ?_, ?_, ?_⟩
      · have e1 : (siteKron (siteSwap (Wf x) (Wf b)) (1 : SiteTensor L S (ls.map Wf) (ls.map Wf)) :
            SiteTensor L S ((x :: b :: ls).map Wf) ((b :: x :: ls).map Wf)) ∈
            P.actual ((x :: b :: ls).map Wf) ((b :: x :: ls).map Wf) :=
          P.tensor_mem _ _ (P.swap_mem (Wf x) (Wf b)) (P.id_mem (ls.map Wf))
        have e2 : (siteKron (1 : SiteTensor L S [Wf b] [Wf b]) (signedPerm f s) :
            SiteTensor L S ((b :: x :: ls).map Wf) ((b :: M).map Wf)) ∈
            P.actual ((b :: x :: ls).map Wf) ((b :: M).map Wf) :=
          P.tensor_mem _ _ (P.id_mem [Wf b]) hmem
        have e := P.comp_mem _ _ e1 e2
        have hk : (mulM (B := WordSiteIdx S ((b :: x :: ls).map Wf))
            (siteKron (1 : SiteTensor L S [Wf b] [Wf b]) (signedPerm f s))
            (siteKron (siteSwap (Wf x) (Wf b)) (1 : SiteTensor L S (ls.map Wf) (ls.map Wf))) :
              SiteTensor L S ((x :: b :: ls).map Wf) ((b :: M).map Wf)) =
            signedPerm (fun y : WordSiteIdx S ((x :: b :: ls).map Wf) => (y.2.1, f (y.1, y.2.2)))
              (fun y => s (y.1, y.2.2) * sgn L.K (siteParity S y.1 * siteParity S y.2.1)) := by
          unfold mulM
          rw [siteKron_one_signedPerm, siteKron_swap_one]
          exact signedPerm_mul _ _ _ _
        rw [← hk]; exact e
      · intro y
        funext p
        change (if p = b then some ⟨Wf b, y.2.1⟩ else atPos M _ (f (y.1, y.2.2)) p) = _
        rw [hat]
        change (if p = b then some ⟨Wf b, y.2.1⟩ else
            (if p = x then some ⟨Wf x, y.1⟩ else atPos ls _ y.2.2 p)) =
          (if p = x then some ⟨Wf x, y.1⟩ else (if p = b then some ⟨Wf b, y.2.1⟩ else
            atPos ls _ y.2.2 p))
        by_cases h1 : p = b
        · subst h1; simp [hxb.symm]
        · simp [h1]
      · intro y
        show s (y.1, y.2.2) * _ = _
        rw [hsgn, ← sgn_add]
        congr 1
        have hbls : b ∉ ls := fun h => Nat.lt_irrefl b (hb b h)
        have agree : ∀ c, c ≠ b → atPos (x :: ls) (List.map Wf (x :: ls)) (y.1, y.2.2) c =
            atPos (x :: b :: ls) _ y c := by
          intro c hc
          change (if c = x then some ⟨Wf x, y.1⟩ else atPos ls _ y.2.2 c) =
            (if c = x then some ⟨Wf x, y.1⟩ else (if c = b then some ⟨Wf b, y.2.1⟩ else
              atPos ls _ y.2.2 c))
          simp [hc]
        rw [insExp_cons_lt _ _ hbx, insExp_congr _ _ x ls fun c hc => (agree c (by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hxb
          · exact fun h => hbls (h ▸ hc))).symm]
        have px : atPos (x :: b :: ls) (List.map Wf (x :: b :: ls)) y x = some ⟨Wf x, y.1⟩ := by
          change (if x = x then some ⟨Wf x, y.1⟩ else atPos (b :: ls) (List.map Wf (b :: ls)) y.2 x) = _
          simp
        have pb : atPos (x :: b :: ls) (List.map Wf (x :: b :: ls)) y b = some ⟨Wf b, y.2.1⟩ := by
          change (if b = x then some ⟨Wf x, y.1⟩ else
            (if b = b then some ⟨Wf b, y.2.1⟩ else atPos ls (List.map Wf ls) y.2.2 b)) = _
          simp [hxb.symm]
        rw [px, pb]
        simp only [parF]
        ring

/-- **A labelled word carried to increasing positions** by graded exchanges, with the Koszul sign
of the parities read in the order of the labels. -/
theorem exists_sortPerm : ∀ (l : List ℕ), l.Nodup →
    ∃ M : List ℕ, M.Pairwise (· < ·) ∧ M.Perm l ∧
    ∃ (f : WordSiteIdx S (l.map Wf) → WordSiteIdx S (M.map Wf))
      (s : WordSiteIdx S (l.map Wf) → L.K),
      (signedPerm f s : SiteTensor L S _ _) ∈ P.actual (l.map Wf) (M.map Wf) ∧
      (∀ y, atPos M _ (f y) = atPos l _ y) ∧
      ∀ y, s y = sgn L.K (kz (fun p => parF (atPos l _ y p)) l)
  | [], _ => ⟨[], List.Pairwise.nil, List.Perm.refl _, id, fun _ => 1, by
      rw [← one_eq_signedPerm]; exact P.id_mem _, fun _ => rfl, fun _ => by simp [kz, sgn]⟩
  | x :: l, nd => by
    obtain ⟨M, hMs, hMp, f, s, hmem, hat, hsgn⟩ := exists_sortPerm l (List.nodup_cons.mp nd).2
    have hxM : x ∉ M := fun h => (List.nodup_cons.mp nd).1 (hMp.subset h)
    obtain ⟨N, hNs, hNp, g, u, hgmem, hgat, hgsgn⟩ := exists_ins P Wf x M hMs hxM
    refine ⟨N, hNs, hNp.trans (List.Perm.cons x hMp), fun y => g (y.1, f y.2),
      fun y => u (y.1, f y.2) * s y.2, ?_, ?_, ?_⟩
    · have e2 : (siteKron (1 : SiteTensor L S [Wf x] [Wf x]) (signedPerm f s) :
          SiteTensor L S ((x :: l).map Wf) ((x :: M).map Wf)) ∈
          P.actual ((x :: l).map Wf) ((x :: M).map Wf) := P.tensor_mem _ _ (P.id_mem [Wf x]) hmem
      have e := P.comp_mem _ _ e2 hgmem
      have hk : (mulM (B := WordSiteIdx S ((x :: M).map Wf)) (signedPerm g u)
          (siteKron (1 : SiteTensor L S [Wf x] [Wf x]) (signedPerm f s)) :
          SiteTensor L S ((x :: l).map Wf) (N.map Wf)) =
          signedPerm (fun y : WordSiteIdx S ((x :: l).map Wf) => g (y.1, f y.2))
            (fun y => u (y.1, f y.2) * s y.2) := by
        unfold mulM
        rw [siteKron_one_signedPerm]
        exact signedPerm_mul _ _ _ _
      rw [← hk]; exact e
    · intro y
      rw [hgat]
      funext p
      change (if p = x then some ⟨Wf x, y.1⟩ else atPos M _ (f y.2) p) =
        (if p = x then some ⟨Wf x, y.1⟩ else atPos l _ y.2 p)
      rw [hat]
    · intro y
      show u (y.1, f y.2) * s y.2 = _
      rw [hgsgn, hsgn, ← sgn_add]
      congr 1
      have hφ : atPos (x :: M) (List.map Wf (x :: M)) (y.1, f y.2) = atPos (x :: l) _ y := by
        funext p
        change (if p = x then some ⟨Wf x, y.1⟩ else atPos M _ (f y.2) p) =
          (if p = x then some ⟨Wf x, y.1⟩ else atPos l _ y.2 p)
        rw [hat]
      rw [hφ]
      unfold insExp
      rw [(List.Perm.map _ hMp).sum_eq]
      simp only [kz]
      congr 1
      refine kz_congr_on _ _ l fun c hc => ?_
      have hcx : c ≠ x := fun h => (List.nodup_cons.mp nd).1 (h ▸ hc)
      have e : atPos (x :: l) (List.map Wf (x :: l)) y c = atPos l (List.map Wf l) y.2 c := by
        change (if c = x then some ⟨Wf x, y.1⟩ else atPos l (List.map Wf l) y.2 c) = _
        simp [hcx]
      rw [e]
where
  /-- `kz` depends only on the values at the listed positions. -/
  kz_congr_on (q q' : ℕ → ZMod 2) : ∀ l : List ℕ, (∀ c ∈ l, q' c = q c) → kz q l = kz q' l
    | [], _ => rfl
    | x :: l, h => by
      simp only [kz]
      rw [kz_congr_on q q' l fun c hc => h c (List.mem_cons_of_mem _ hc)]
      congr 1
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rw [h x List.mem_cons_self, h c (List.mem_cons_of_mem _ hc)]

end WordPerm

end SymPlGH.Evaluation.Odd.Overlap
