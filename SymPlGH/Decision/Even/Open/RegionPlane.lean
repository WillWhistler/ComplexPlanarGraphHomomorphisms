module

public import SymPlGH.Decision.Even.Open.BBRegions
public import SymPlGH.Decision.Even.Open.M2Region
public import SymPlGH.Decision.Even.Open.LPRegion

/-!
# The region maps of the moves are plane

Section 14 and Theorem 42.1 (a strip subdivides an edge and a decoder cup joins only old wires; the
comparisons, all products and adjoints, and the cups used by the folded move are allowed):
the maps the moves put into the white regions are plane composites of the old maps and cups. In the terms of
`PlaneMaps` (juxtaposition at any position `insert'`, rotation `rot`, the cup of a word `cup`):

* `cup_insertF_mem`: a cup inserted into a plane map (M2, `insertCup`);
* `absorbMap_mem`: an old map rotated and nested in two cups (the block of an absorbed face);
* `bbMerge_eq`, `bbMerge_mem`: the merged face of a black bigon is the block of `W₁` inserted into the rotated map of
  `W₂`;
* `boMerge_eq`, `boMerge_mem`: the outer content after BO is the block of the second interval inserted into the map of
  the first;
* `insertF_prod_left`, `insertF_prod_right`: an insertion into one of the two interval maps of the outer content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

variable {dim : ℕ → ℕ}

/-- A list splits at any length up to its own. -/
theorem split_len {l : List ℕ} (n : ℕ) {m : ℕ} (h : l.length = n + m) :
    ∃ a b, l = a ++ b ∧ a.length = n ∧ b.length = m :=
  ⟨l.take n, l.drop n, (List.take_append_drop n l).symm, by simp [h], by simp [h]⟩

/-- The block of an absorbed face on a list cut into its six slices. -/
theorem absorbMap_apply (R : List ℕ → ℂ) (a b u v b' a' : List ℕ) (hb : b'.length = b.length) :
    absorbMap R a.length b.length u.length v.length (a ++ b ++ u ++ v ++ b' ++ a') =
      R (v ++ u) * ((if b.reverse = b' then 1 else 0) * (if a = a'.reverse then 1 else 0)) := by
  simp only [absorbMap, List.append_assoc]
  have t : ∀ (x y : List ℕ) (n : ℕ), x.length = n → (x ++ y).take n = x ∧ (x ++ y).drop n = y :=
    fun x y n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t a _ _ rfl).2, (t a _ _ rfl).1, (t b _ _ rfl).2, (t b _ _ rfl).1, (t u _ _ rfl).2, (t u _ _ rfl).1,
    (t v _ _ rfl).2, (t v _ _ rfl).1, (t b' _ _ hb).2, (t b' _ _ hb).1]

variable (PM : PlaneMaps dim ℂ)

/-- **A cup inserted into a plane map is plane** (M2: the cup of the renamed interval and the strip legs). -/
theorem cup_insertF_mem {U V Y : Word} {R : List ℕ → ℂ} (hR : PM.mem (U ++ V) R) :
    PM.mem (U ++ (Y ++ WordNode.dualWord Y) ++ V)
      (PlaneMaps.insertF U.length (Y ++ WordNode.dualWord Y).length R (cupLen Y.length)) :=
  PM.insert' hR (PM.cup Y)

/-- **The block of an absorbed face is plane**: the old map on `V U`, rotated to `U V`, inside the cup of `A₂` inside the
cup of `A₁`. -/
theorem absorbMap_mem {R : List ℕ → ℂ} {A₁ A₂ Uw Vw : Word} (hR : PM.mem (Vw ++ Uw) R) :
    PM.mem (A₁ ++ A₂ ++ Uw ++ Vw ++ WordNode.dualWord A₂ ++ WordNode.dualWord A₁)
      (absorbMap R A₁.length A₂.length Uw.length Vw.length) := by
  have h1 := PM.rot hR
  have h2 := PM.insert' (PM.cup A₂) h1
  have h3 := PM.insert' (PM.cup A₁) h2
  refine PM.ext (PM.cast h3 (by simp only [List.append_assoc])) fun l hl => ?_
  have hlen : l.length = A₁.length + A₂.length + Uw.length + Vw.length + A₂.length + A₁.length := by
    rw [← hl.length_eq]; simp [length_dualWord]; omega
  obtain ⟨l₅, a', rfl, h₅, ha'⟩ := split_len (A₁.length + A₂.length + Uw.length + Vw.length + A₂.length) hlen
  obtain ⟨l₄, b', rfl, h₄, hb'⟩ := split_len (A₁.length + A₂.length + Uw.length + Vw.length) h₅
  obtain ⟨l₃, v, rfl, h₃, hv⟩ := split_len (A₁.length + A₂.length + Uw.length) h₄
  obtain ⟨l₂, u, rfl, h₂, hu⟩ := split_len (A₁.length + A₂.length) h₃
  obtain ⟨a, b, rfl, ha, hb⟩ := split_len A₁.length h₂
  have e : a ++ b ++ u ++ v ++ b' ++ a' = a ++ (b ++ (u ++ v) ++ b') ++ a' := by simp only [List.append_assoc]
  rw [e, PlaneMaps.insertF_apply _ _ a (b ++ (u ++ v) ++ b') a' ha
      (by simp [hb, hu, hv, hb', length_dualWord]),
    PlaneMaps.insertF_apply _ _ b (u ++ v) b' hb (by simp [hu, hv]), ← e, ← ha, ← hb, ← hu, ← hv,
    absorbMap_apply R a b u v b' a' (hb'.trans hb.symm)]
  simp only [List.drop_left' rfl, List.take_left' rfl]
  have i₁ : (if a' = a.reverse then (1 : ℂ) else 0) = if a = a'.reverse then 1 else 0 := by
    split_ifs with p q q
    · rfl
    · exact absurd (by rw [p, List.reverse_reverse]) q
    · exact absurd (by rw [q, List.reverse_reverse]) p
    · rfl
  have i₂ : (if b' = b.reverse then (1 : ℂ) else 0) = if b.reverse = b' then 1 else 0 := by
    split_ifs with p q q
    · rfl
    · exact absurd p.symm q
    · exact absurd q.symm p
    · rfl
  rw [i₁, i₂]
  ring

/-- The merged map of a black bigon on a list cut into its nine slices. -/
theorem bbMerge_apply (R₁ R₂ : List ℕ → ℂ) (a₂ j py ly a₁ i lx px b₂ : List ℕ) (h₁ : px.length = py.length)
    (h₂ : lx.length = ly.length) :
    bbMerge R₁ R₂ a₂.length j.length py.length ly.length a₁.length i.length
        (a₂ ++ j ++ py ++ ly ++ a₁ ++ i ++ lx ++ px ++ b₂) =
      R₂ (j ++ b₂ ++ a₂) * R₁ (i ++ a₁) * ((if py = px.reverse then 1 else 0) * (if lx = ly.reverse then 1 else 0)) := by
  simp only [bbMerge, List.append_assoc]
  have t : ∀ (x y : List ℕ) (n : ℕ), x.length = n → (x ++ y).take n = x ∧ (x ++ y).drop n = y :=
    fun x y n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t a₂ _ _ rfl).2, (t a₂ _ _ rfl).1, (t j _ _ rfl).2, (t j _ _ rfl).1, (t py _ _ rfl).2, (t py _ _ rfl).1,
    (t ly _ _ rfl).2, (t ly _ _ rfl).1, (t a₁ _ _ rfl).2, (t a₁ _ _ rfl).1, (t i _ _ rfl).2, (t i _ _ rfl).1,
    (t lx _ _ h₂).2, (t lx _ _ h₂).1, (t px _ _ h₁).2, (t px _ _ h₁).1]

/-- The outer map after BO on a list cut into its eight slices. -/
theorem boMerge_apply (R : List ℕ → ℂ) (u₂ c₁ c₂ u₁ v₂ d₁ d₂ v₁ : List ℕ) (h₁ : d₁.length = c₂.length)
    (h₂ : d₂.length = c₁.length) :
    boMerge R u₂.length c₁.length c₂.length u₁.length v₂.length (u₂ ++ c₁ ++ c₂ ++ u₁ ++ v₂ ++ d₁ ++ d₂ ++ v₁) =
      R (u₂ ++ v₁ ++ v₂ ++ u₁) * ((if c₂.reverse = d₁ then 1 else 0) * (if c₁ = d₂.reverse then 1 else 0)) := by
  simp only [boMerge, List.append_assoc]
  have t : ∀ (x y : List ℕ) (n : ℕ), x.length = n → (x ++ y).take n = x ∧ (x ++ y).drop n = y :=
    fun x y n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t u₂ _ _ rfl).2, (t u₂ _ _ rfl).1, (t c₁ _ _ rfl).2, (t c₁ _ _ rfl).1, (t c₂ _ _ rfl).2, (t c₂ _ _ rfl).1,
    (t u₁ _ _ rfl).2, (t u₁ _ _ rfl).1, (t v₂ _ _ rfl).2, (t v₂ _ _ rfl).1, (t d₁ _ _ h₁).2, (t d₁ _ _ h₁).1,
    (t d₂ _ _ h₂).2, (t d₂ _ _ h₂).1]

/-- The indicator of `x = y` equals the indicator of `y = x`. -/
theorem ite_eq_comm_one (x y : List ℕ) :
    (if x = y then (1 : ℂ) else 0) = if y = x then 1 else 0 := by
  split_ifs with p q q
  · rfl
  · exact absurd p.symm q
  · exact absurd q.symm p
  · rfl

/-- **The merged face of a black bigon is plane**: the block of `W₁` (cups `zpy`/`zpx`, `zLy`/`zLx` around its old map
`R₁`) inserted into the map `R₂` of `W₂` rotated to begin with its last part. The words: `Wa₂ Wj` and `Wb` the parts of
the reading of `W₂`, `A₁ = zpy`, `A₂ = zLy` reversed, `Uw = a₁`, `Vw = zI`. -/
theorem bbMerge_mem {R₁ R₂ : List ℕ → ℂ} {Wa₂ Wj Wb A₁ A₂ Uw Vw : Word} (hR₁ : PM.mem (Vw ++ Uw) R₁)
    (hR₂ : PM.mem (Wj ++ Wb ++ Wa₂) R₂) :
    PM.mem (Wa₂ ++ Wj ++ (A₁ ++ A₂ ++ Uw ++ Vw ++ WordNode.dualWord A₂ ++ WordNode.dualWord A₁) ++ Wb)
      (bbMerge R₁ R₂ Wa₂.length Wj.length A₁.length A₂.length Uw.length Vw.length) := by
  have h1 := PM.cast (PM.rot hR₂) (show Wa₂ ++ (Wj ++ Wb) = (Wa₂ ++ Wj) ++ Wb by simp)
  have h2 := PM.insert' h1 (absorbMap_mem PM (A₁ := A₁) (A₂ := A₂) hR₁)
  refine PM.ext h2 fun l hl => ?_
  have hlen : l.length = Wa₂.length + Wj.length + A₁.length + A₂.length + Uw.length + Vw.length + A₂.length +
      A₁.length + Wb.length := by
    rw [← hl.length_eq]; simp [length_dualWord]; omega
  obtain ⟨l₈, b₂, rfl, h₈, hb₂⟩ := split_len _ hlen
  obtain ⟨l₇, px, rfl, h₇, hpx⟩ := split_len _ h₈
  obtain ⟨l₆, lx, rfl, h₆, hlx⟩ := split_len _ h₇
  obtain ⟨l₅, i, rfl, h₅, hi⟩ := split_len _ h₆
  obtain ⟨l₄, a₁, rfl, h₄, ha₁⟩ := split_len _ h₅
  obtain ⟨l₃, ly, rfl, h₃, hly⟩ := split_len _ h₄
  obtain ⟨l₂, py, rfl, h₂, hpy⟩ := split_len _ h₃
  obtain ⟨a₂, j, rfl, ha₂, hj⟩ := split_len _ h₂
  have e : a₂ ++ j ++ py ++ ly ++ a₁ ++ i ++ lx ++ px ++ b₂ =
      (a₂ ++ j) ++ (py ++ ly ++ a₁ ++ i ++ lx ++ px) ++ b₂ := by simp only [List.append_assoc]
  rw [e, PlaneMaps.insertF_apply _ _ (a₂ ++ j) _ b₂ (by simp [ha₂, hj])
      (by simp [hpy, hly, ha₁, hi, hlx, hpx, length_dualWord]), ← e, ← hpy, ← hly, ← ha₁, ← hi,
    absorbMap_apply R₁ py ly a₁ i lx px (by rw [hlx, hly]), ← ha₂, ← hj,
    bbMerge_apply R₁ R₂ a₂ j py ly a₁ i lx px b₂ (by rw [hpx, hpy]) (by rw [hlx, hly])]
  simp only [List.drop_left' rfl, List.take_left' rfl, List.append_assoc]
  rw [ite_eq_comm_one ly.reverse lx]
  ring

/-- **The outer content after BO is plane**: with the old content `g₁` on the first interval and `g₂` on the second,
the block of the second (cups around `g₂`) inserted into `g₁`, the two pieces read one after the other. -/
theorem boMerge_mem {R g₁ g₂ : List ℕ → ℂ} {WU₁ WU₂ WV₁ WV₂ A₁ A₂ : Word} (hg₁ : PM.mem (WU₂ ++ WV₁) g₁)
    (hg₂ : PM.mem (WV₂ ++ WU₁) g₂)
    (hR : ∀ l, R l = g₁ (l.take (WU₂ ++ WV₁).length) * g₂ (l.drop (WU₂ ++ WV₁).length)) :
    PM.mem (WU₂ ++ (A₁ ++ A₂ ++ WU₁ ++ WV₂ ++ WordNode.dualWord A₂ ++ WordNode.dualWord A₁) ++ WV₁)
      (boMerge R WU₂.length A₁.length A₂.length WU₁.length WV₂.length) := by
  have h2 := PM.insert' hg₁ (absorbMap_mem PM (A₁ := A₁) (A₂ := A₂) hg₂)
  refine PM.ext h2 fun l hl => ?_
  have hlen : l.length = WU₂.length + A₁.length + A₂.length + WU₁.length + WV₂.length + A₂.length + A₁.length +
      WV₁.length := by
    rw [← hl.length_eq]; simp [length_dualWord]; omega
  obtain ⟨l₇, v₁, rfl, h₇, hv₁⟩ := split_len _ hlen
  obtain ⟨l₆, d₂, rfl, h₆, hd₂⟩ := split_len _ h₇
  obtain ⟨l₅, d₁, rfl, h₅, hd₁⟩ := split_len _ h₆
  obtain ⟨l₄, v₂, rfl, h₄, hv₂⟩ := split_len _ h₅
  obtain ⟨l₃, u₁, rfl, h₃, hu₁⟩ := split_len _ h₄
  obtain ⟨l₂, c₂, rfl, h₂, hc₂⟩ := split_len _ h₃
  obtain ⟨u₂, c₁, rfl, hu₂, hc₁⟩ := split_len _ h₂
  have e : u₂ ++ c₁ ++ c₂ ++ u₁ ++ v₂ ++ d₁ ++ d₂ ++ v₁ = u₂ ++ (c₁ ++ c₂ ++ u₁ ++ v₂ ++ d₁ ++ d₂) ++ v₁ := by
    simp only [List.append_assoc]
  rw [e, PlaneMaps.insertF_apply _ _ u₂ _ v₁ hu₂
      (by simp [hc₁, hc₂, hu₁, hv₂, hd₁, hd₂, length_dualWord]), ← e, ← hc₁, ← hc₂, ← hu₁, ← hv₂,
    absorbMap_apply g₂ c₁ c₂ u₁ v₂ d₁ d₂ (by rw [hd₁, hc₂]), ← hu₂,
    boMerge_apply R u₂ c₁ c₂ u₁ v₂ d₁ d₂ v₁ (by rw [hd₁, hc₂]) (by rw [hd₂, hc₁]), hR]
  have e₁ : (u₂ ++ v₁ ++ v₂ ++ u₁).take (WU₂ ++ WV₁).length = u₂ ++ v₁ := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc u₂, List.take_left' (by simp [hu₂, hv₁])]
  have e₂ : (u₂ ++ v₁ ++ v₂ ++ u₁).drop (WU₂ ++ WV₁).length = v₂ ++ u₁ := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc u₂, List.drop_left' (by simp [hu₂, hv₁])]
  rw [e₁, e₂]
  ring

/-- **An insertion into the first of two interval maps** (the outer content with one piece, the block inserted before the
second mark). -/
theorem insertF_prod_left (g₁ g₂ s : List ℕ → ℂ) {p k m : ℕ} (hp : p ≤ k) (l : List ℕ) :
    SymPlGH.Decision.Even.PlaneMaps.insertF p m (fun l' => g₁ (l'.take k) * g₂ (l'.drop k)) s l =
      SymPlGH.Decision.Even.PlaneMaps.insertF p m g₁ s (l.take (k + m)) * g₂ (l.drop (k + m)) := by
  unfold SymPlGH.Decision.Even.PlaneMaps.insertF
  dsimp only
  have e1 : (l.take p ++ l.drop (p + m)).take k = (l.take (k + m)).take p ++ (l.take (k + m)).drop (p + m) := by
    rw [List.take_take, List.drop_take, List.take_append, List.take_take, List.length_take]
    by_cases hl : p ≤ l.length
    · rw [min_eq_left hl, min_eq_left (by omega : p ≤ k + m), min_eq_right hp]
      congr 1
      congr 1
      omega
    · have hl' : l.length < p := not_le.mp hl
      rw [min_eq_right hl'.le, min_eq_left (by omega : p ≤ k + m)]
      simp [List.drop_eq_nil_of_le (show l.length ≤ p + m by omega),
        List.take_of_length_le (show l.length ≤ p by omega)]
      omega
  have e2 : (l.take p ++ l.drop (p + m)).drop k = l.drop (k + m) := by
    rw [List.drop_append]
    by_cases hl : p ≤ l.length
    · rw [List.length_take, min_eq_left hl, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.drop_drop]
      congr 1
      omega
    · have hl' : l.length < p := not_le.mp hl
      simp [List.drop_eq_nil_of_le (show l.length ≤ p + m by omega), List.drop_eq_nil_of_le (show l.length ≤ k + m by omega),
        List.drop_eq_nil_of_le (show (l.take p).length ≤ k by simp; omega)]
  have e3 : ((l.take (k + m)).drop p).take m = (l.drop p).take m := by
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  rw [e1, e2, e3]
  ring

/-- **An insertion into the second of two interval maps** (the block inserted after the second mark). -/
theorem insertF_prod_right (g₁ g₂ s : List ℕ → ℂ) {p k m : ℕ} (hp : k ≤ p) (l : List ℕ) :
    SymPlGH.Decision.Even.PlaneMaps.insertF p m (fun l' => g₁ (l'.take k) * g₂ (l'.drop k)) s l =
      g₁ (l.take k) * SymPlGH.Decision.Even.PlaneMaps.insertF (p - k) m g₂ s (l.drop k) := by
  unfold SymPlGH.Decision.Even.PlaneMaps.insertF
  dsimp only
  have e1 : (l.take p ++ l.drop (p + m)).take k = l.take k := by
    rw [List.take_append, List.take_take, List.length_take, min_eq_left hp]
    rcases Nat.lt_or_ge l.length p with hl | hl
    · rw [List.drop_eq_nil_of_le (show l.length ≤ p + m by omega), List.take_nil, List.append_nil]
    · rw [min_eq_left hl, show k - p = 0 by omega, List.take_zero, List.append_nil]
  have e2 : (l.take p ++ l.drop (p + m)).drop k = (l.drop k).take (p - k) ++ (l.drop k).drop (p - k + m) := by
    rw [List.drop_append, List.length_take, List.drop_take]
    rcases Nat.lt_or_ge l.length p with hl | hl
    · rw [List.drop_eq_nil_of_le (show l.length ≤ p + m by omega), List.drop_nil,
        List.drop_eq_nil_of_le (show (l.drop k).length ≤ p - k + m by simp; omega)]
    · rw [min_eq_left hl, show k - p = 0 by omega, List.drop_zero, List.drop_drop]
      congr 2
      omega
  have e3 : ((l.drop k).drop (p - k)).take m = (l.drop p).take m := by
    rw [List.drop_drop]
    congr 2
    omega
  rw [e1, e2, e3]
  ring

/-- **The map of a retired tree is plane** when the state of the closed tree is, read with the legs taken from the
region reversed (the cap) and the second cup legs in the order of the reading: the closed tree inserted after the block
`K` of the old map and capped against it. -/
theorem retireMap_mem {R X : List ℕ → ℂ} {Pw WK Sw C₁ C₂ : Word} (hR : PM.mem (Pw ++ WK ++ Sw) R)
    (hX : PM.mem (WordNode.dualWord WK ++ C₁ ++ C₂) fun l =>
      X ((l.take WK.length).reverse ++ (l.drop WK.length).take C₁.length ++ (l.drop (WK.length + C₁.length)).reverse)) :
    PM.mem (Pw ++ C₁ ++ C₂ ++ Sw) (retireMap dim WK R X Pw.length C₁.length C₂.length) := by
  have h1 := PM.insert' (U := Pw ++ WK) (V := Sw) hR hX
  have h2 := PM.cap (u := Pw) (Y := WK) (v := C₁ ++ C₂ ++ Sw) (PM.cast h1 (by simp only [List.append_assoc]))
  refine PM.ext (PM.cast h2 (by simp only [List.append_assoc])) fun l hl => ?_
  have hlen : l.length = Pw.length + C₁.length + C₂.length + Sw.length := by
    rw [← hl.length_eq]; simp; omega
  obtain ⟨l₃, s', rfl, h₃, hs⟩ := split_len _ hlen
  obtain ⟨l₂, c₂, rfl, h₂, hc₂⟩ := split_len _ h₃
  obtain ⟨p, c₁, rfl, hp, hc₁⟩ := split_len _ h₂
  unfold retireMap
  refine sumOver_congr dim WK fun a ha => ?_
  have hal : a.length = WK.length := ha.length_eq.symm
  have e₁ : (p ++ c₁ ++ c₂ ++ s').take Pw.length = p := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hp]
  have e₂ : (p ++ c₁ ++ c₂ ++ s').drop Pw.length = c₁ ++ c₂ ++ s' := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' hp, List.append_assoc]
  rw [e₁, e₂]
  have e₃ : p ++ a ++ a.reverse ++ (c₁ ++ c₂ ++ s') = (p ++ a) ++ (a.reverse ++ c₁ ++ c₂) ++ s' := by
    simp only [List.append_assoc]
  rw [e₃, SymPlGH.Decision.Even.PlaneMaps.insertF_apply _ _ (p ++ a) _ s' (by simp [hp, hal])
    (by simp [hal, hc₁, hc₂, length_dualWord])]
  have t : ∀ (x y : List ℕ) (n : ℕ), x.length = n → (x ++ y).take n = x ∧ (x ++ y).drop n = y :=
    fun x y n h => ⟨List.take_left' h, List.drop_left' h⟩
  have f₁ : (a.reverse ++ c₁ ++ c₂).take WK.length = a.reverse := by
    rw [List.append_assoc]; exact (t _ _ _ (by simp [hal])).1
  have f₂ : ((a.reverse ++ c₁ ++ c₂).drop WK.length).take C₁.length = c₁ := by
    rw [List.append_assoc, (t _ _ _ (by simp [hal])).2]; exact (t _ _ _ hc₁).1
  have f₃ : (a.reverse ++ c₁ ++ c₂).drop (WK.length + C₁.length) = c₂ := by
    rw [List.append_assoc, ← List.drop_drop, (t _ _ _ (by simp [hal])).2]; exact (t _ _ _ hc₁).2
  rw [f₁, f₂, f₃, List.reverse_reverse]
  have k₁ : (c₁ ++ c₂ ++ s').take C₁.length = c₁ := by
    rw [List.append_assoc]; exact (t _ _ _ hc₁).1
  have k₂ : ((c₁ ++ c₂ ++ s').drop C₁.length).take C₂.length = c₂ := by
    rw [List.append_assoc, (t _ _ _ hc₁).2]; exact (t _ _ _ hc₂).1
  have k₃ : ((c₁ ++ c₂ ++ s').drop C₁.length).drop C₂.length = s' := by
    rw [List.append_assoc, (t _ _ _ hc₁).2]; exact (t _ _ _ hc₂).2
  rw [k₁, k₂, k₃]

end SymPlGH.Decision.Even.Open
