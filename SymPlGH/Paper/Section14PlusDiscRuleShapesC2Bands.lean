module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Band

/-!
# Rule 2 along a whole band (Lemma 14.51, a whole string wrapping a disc)

A string `X = x₁ ⋯ x_k` wrapping a disc `Y` expands to the read cups of its letters nested from the outside in, the
identities of `X` and of its dual, and the identities of `X` and of its dual around `Y` (`bandX`). Rule 2 is applied once
for each letter, from the outside in: the value of the wrap at a station is the composite of the maps `Ω` of the letters
(`bandStages`) at the value of `Y` at the station reached through the matchings of the dual letters (`bandX_stationRow`).
The map of a letter is read off the labels of its gate and the top label of the regrouped inner disc (`bandStageData`,
`bandMapsOf`).

* `bandLeftW`, `bandRightW`, `bandCupW`, `bandCupE`, `idsE`, `bandX`: the words, the nested read cups, the identities and
  the expansion of a wrap by a band;
* `bandNext`, `bandInner`: the regrouped labels of the rest of the band and the labels of the wrapped disc;
* `bandStageMap`, `bandStages`, `bandStageData`, `bandMapsOf`: the maps `Ω` of the letters and their discrete data;
* `bandX_stationRow`: **Rule 2 along a band**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The expansion of a wrap by a band -/

section Words

variable {n : ℕ} {S : CouponSignature n} {ι : Type} (fa fb : ι → Fin n)

/-- The left letters of a band, from the outside in. -/
def bandLeftW (Xs : List ι) : List (Fin n) := Xs.map fa

/-- The right letters of a band, in their order on the front (the outer one last). -/
def bandRightW : List ι → List (Fin n)
  | [] => []
  | x :: X => bandRightW X ++ [fb x]

/-- The output word of the nested cups of a band. -/
def bandCupW : List ι → List (Fin n)
  | [] => []
  | x :: X => [fa x] ++ (bandCupW X ++ [fb x])

theorem bandW_eq : ∀ Xs : List ι, bandLeftW fa Xs ++ bandRightW fb Xs = [] ++ bandCupW fa fb Xs
  | [] => rfl
  | x :: X => by
      have h := bandW_eq X
      simp only [bandLeftW, List.nil_append] at h
      simp only [bandLeftW, bandRightW, bandCupW, List.map_cons, List.nil_append, 
        List.cons_append, ← h, List.append_assoc]

/-- The right letters of a band are the reversed dual letters read from the outside in. -/
theorem bandRightW_eq_reverse : ∀ Xs : List ι, bandRightW fb Xs = (Xs.map fb).reverse
  | [] => rfl
  | x :: X => by simp [bandRightW, bandRightW_eq_reverse X]

/-- **The identities of a word**, nested from the left. -/
def idsE : (w : List (Fin n)) → Expr S w w
  | [] => Expr.id []
  | [a] => Expr.id [a]
  | a :: a' :: w => Expr.tensor (Expr.id [a]) (idsE (a' :: w))

variable {fa fb} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The nested read cups of a band**: the read cup of the outer letter around the cups of the rest. -/
def bandCupE : (Xs : List ι) → Expr S [] (bandCupW fa fb Xs)
  | [] => Expr.id []
  | [x] => rc x
  | x :: x' :: X => Expr.comp (rc x) (Expr.tensor (Expr.id [fa x]) (Expr.tensor (bandCupE (x' :: X)) (Expr.id [fb x])))

/-- **The expansion of a wrap by a band** around the wrapped disc `Y`: the nested read cups beside the empty identity,
then the identities of the band and its dual, then the identities of the band and its dual around `Y`. -/
abbrev bandX (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) :
    Expr S [] (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) :=
  bandIn (bandCupE rc Xs) (Expr.tensor (idsE (bandLeftW fa Xs)) (idsE (bandRightW fb Xs))) (idsE _) (idsE _) Y
    (bandW_eq fa fb Xs)

example (x x' : ι) (X : List ι) {w : List (Fin n)} (Y : Expr S [] w) :
    bandX rc (x :: x' :: X) Y = bandE (rc x) (bandCupE rc (x' :: X))
      (Expr.tensor (idsE (bandLeftW fa (x :: x' :: X))) (idsE (bandRightW fb (x :: x' :: X))))
      (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x :: x' :: X))) Y (bandW_eq fa fb (x :: x' :: X)) :=
  rfl

end Words

/-! ## Rule 2 along a band -/

section Rule

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- The labels of an expression from the labels of it read on an equal source word. -/
def castSourceLabInv {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) : Expr.Labels R.Perms readers e := by
  subst h
  exact ℓ

theorem castSourceLab_castSourceLabInv {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) :
    castSourceLab h e (castSourceLabInv h e ℓ) = ℓ := by
  subst h
  rfl

theorem castSourceLabInv_castSourceLab {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) : castSourceLabInv h e (castSourceLab h e ℓ) = ℓ := by
  subst h
  rfl

theorem natOne_idsE : ∀ w : List (Fin n), NatOne (laws := laws) T mat A (idsE (S := S) w)
  | [] => natOne_id []
  | [a] => natOne_id [a]
  | a :: a' :: w => natOne_tensor (natOne_id [a]) (natOne_idsE (a' :: w))

variable {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

variable (T act) in
/-- **The regrouped labels of a band at its outer letter** (those of `bandFLab`), from consistent labels of the
expansion. -/
def bandFull (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y)) :
    Expr.Labels R.Perms readers (bandF (rc x) (bandX rc (x' :: X) Y)) :=
  bandFLab T act ρ (rc x) (bandCupE rc (x' :: X))
    (Expr.tensor (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))))
    (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))) Y (bandW_eq fa fb (x' :: X))
    (natOne_tensor (natOne_idsE (laws := laws) (T := T) (mat := mat) (A := A) _) (natOne_idsE _))
    (natOne_idsE _) (natOne_idsE _) μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
    (castSourceLabInv (bandW_eq fa fb (x :: x' :: X)) _ μ.2.2).2.2.2.2.2.1

variable (T act) in
/-- **The labels of the wrap by the rest of a band**, regrouped from labels of the wrap by the band. -/
def bandNext (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y)) :
    Expr.Labels R.Perms readers (bandX rc (x' :: X) Y) :=
  (bandFull (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ).2.2.2.2.2.1

/-- **The labels of the wrapped disc** read off labels of the expansion of a wrap by a band. -/
def bandInner (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) : Expr.Labels R.Perms readers Y :=
  (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.2.2.2.1

example (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y)) :
    (bandFull (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ).2.1 =
      compLab T act ρ (Expr.tensor (Expr.id []) (rc x))
        (Expr.tensor (Expr.id [fa x]) (Expr.id [fb x]) : Expr S [fa x, fb x] ([fa x] ++ ([] ++ [fb x])))
        (tensorLab T act ρ (Expr.id []) (rc x) 1 μ.2.1.2.2.2.1) (tensorLab T act ρ (Expr.id [fa x]) (Expr.id [fb x]) 1 1) :=
  rfl

/-- The inner labels are preserved when passing to the rest of the band. -/
theorem bandInner_bandNext (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y)) :
    bandInner rc (x' :: X) Y (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ) =
      bandInner rc (x :: x' :: X) Y μ := by
  unfold bandInner bandNext bandFull bandFLab
  erw [castSourceLabInv_castSourceLab]
  rfl

variable (T act) in
/-- **The labels of the gate of the last letter of a band** read off labels of its expansion. -/
def bandGate1 (ρ : H) (x : ι) {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc [x] Y)) :
    Expr.Labels R.Perms readers (bandG (rc x)) :=
  compLab T act ρ (Expr.tensor (Expr.id []) (rc x))
    (Expr.tensor (Expr.id [fa x]) (Expr.id [fb x]) : Expr S [fa x, fb x] ([fa x] ++ ([] ++ [fb x])))
    μ.2.1 (castSourceLabInv (bandW_eq fa fb [x]) _ μ.2.2).2.1


/-- The front of a wrap by a band: the numbers `tL` of the left letters (from the outside in), the front `tX` of the
wrapped disc and the numbers `tRr` of the right letters (from the outside in, read reversed). -/
abbrev bandFront (tL tX tRr : TSel readers) : TSel readers := tL ++ (tX ++ tRr.reverse)

variable (ML T mat A readers hreaders act)

/-- **The map `Ω` of a letter of a band**: the map of the wrap with the gate of the letter at the labels `gl`, the
numbers `s`, `t` of the two ends of the letter, the front `V` of the inner disc with its list `g`, at the stations
`c`, `c₂`. -/
def bandStageMap (x : ι) (s t : Σ a : Fin n, Fin (readers a)) (ρ : H) (V : List (Fin n))
    (gl : Expr.Labels R.Perms readers (bandG (rc x))) (g : R.Perms) (c c₂ : Fin M.blocks) :
    M.PRow →ₗ[L.K] M.PRow :=
  wrapMap ML T mat A readers hreaders
    (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ * 1) ρ (bandG (rc x)) gl 1 1))
    ρ (leftLift T.σ (V ++ [fb x]) ρ) g s.1 t.1 [] s.2 t.2 c c₂

/-- The station reached from `c` through the matching of the dual letter numbered `t` at the right lift `ρ`. -/
def bandNextStation (ρ : H) (t : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks) : Fin M.blocks :=
  (M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2] c).getD c

/-- The right lift of the wrapped disc: past the right letters `tRr` of the band, from the outside in. -/
def bandInLift : TSel readers → H → H
  | [], ρ => ρ
  | t :: tRr, ρ => bandInLift tRr (leftLift T.σ [t.1] ρ)

/-- The station of the wrapped disc: reached through the matchings of the right letters of the band. -/
def bandInStation : TSel readers → H → Fin M.blocks → Fin M.blocks
  | [], _, c => c
  | t :: tRr, ρ, c => bandInStation tRr (leftLift T.σ [t.1] ρ) (bandNextStation T readers hreaders ρ t c)

/-- The matchings of the right letters of a band are defined along the way. -/
def BandChain : TSel readers → H → Fin M.blocks → Prop
  | [], _, _ => True
  | t :: tRr, ρ, c => (M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2] c).isSome ∧
      BandChain tRr (leftLift T.σ [t.1] ρ) (bandNextStation T readers hreaders ρ t c)

/-- **The maps `Ω` of the letters of a band**, from the outside in: at each letter the map of the wrap with its gate at
the regrouped labels (`bandFull`, `bandGate1` at the last letter) and the top label of the regrouped inner disc. -/
def bandStages {w : List (Fin n)} (Y : Expr S [] w) : (Xs : List ι) → H → TSel readers → TSel readers →
    Fin M.blocks → Expr.Labels R.Perms readers (bandX rc Xs Y) → List (M.PRow →ₗ[L.K] M.PRow)
  | [x], ρ, s :: _, t :: _, c, μ =>
      [bandStageMap ML T mat A readers hreaders rc x s t ρ w (bandGate1 T act rc ρ x Y μ)
        (Expr.top Y (bandInner rc [x] Y μ)) c (bandNextStation T readers hreaders ρ t c)]
  | x :: x' :: X, ρ, s :: tL, t :: tRr, c, μ =>
      bandStageMap ML T mat A readers hreaders rc x s t ρ (bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)))
          (bandFull (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ).2.1
          (Expr.top (bandX rc (x' :: X) Y) (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ)) c
          (bandNextStation T readers hreaders ρ t c) ::
        bandStages Y (x' :: X) (leftLift T.σ [t.1] ρ) tL tRr (bandNextStation T readers hreaders ρ t c)
          (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ)
  | _, _, _, _, _, _ => []

/-- **The discrete data of the maps `Ω` of the letters of a band**, from the outside in: at each letter, the letter,
the labels of its gate (`bandFull`, `bandGate1` at the last letter) and the top label of the regrouped inner disc. -/
def bandStageData {w : List (Fin n)} (Y : Expr S [] w) : (Xs : List ι) → H → TSel readers →
    Expr.Labels R.Perms readers (bandX rc Xs Y) →
    List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms)
  | [x], ρ, _ :: _, μ => [⟨x, bandGate1 T act rc ρ x Y μ, Expr.top Y (bandInner rc [x] Y μ)⟩]
  | x :: x' :: X, ρ, t :: tRr, μ =>
      ⟨x, (bandFull (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ).2.1,
          Expr.top (bandX rc (x' :: X) Y) (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ)⟩ ::
        bandStageData Y (x' :: X) (leftLift T.σ [t.1] ρ) tRr
          (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ)
  | _, _, _, _ => []

/-- **The maps `Ω` of the letters of a band at given discrete data** (the labels of the gate and the top label of the
inner disc at each letter), the numbers, lifts and stations being those of the band. -/
def bandMapsOf {w : List (Fin n)} : (Xs : List ι) → H → TSel readers → TSel readers → Fin M.blocks →
    List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms) → List (M.PRow →ₗ[L.K] M.PRow)
  | [_], ρ, s :: _, t :: _, c, p :: _ =>
      [bandStageMap ML T mat A readers hreaders rc p.1 s t ρ w p.2.1 p.2.2 c (bandNextStation T readers hreaders ρ t c)]
  | _ :: x' :: X, ρ, s :: tL, t :: tRr, c, p :: ps =>
      bandStageMap ML T mat A readers hreaders rc p.1 s t ρ (bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)))
          p.2.1 p.2.2 c (bandNextStation T readers hreaders ρ t c) ::
        bandMapsOf (w := w) (x' :: X) (leftLift T.σ [t.1] ρ) tL tRr (bandNextStation T readers hreaders ρ t c) ps
  | _, _, _, _, _, _ => []

/-- The composite of a list of maps, the first outermost. -/
def bandComp (Ωs : List (M.PRow →ₗ[L.K] M.PRow)) : M.PRow →ₗ[L.K] M.PRow :=
  Ωs.foldr (fun Ω F => Ω ∘ₗ F) LinearMap.id

variable {ML T mat A readers hreaders act}

theorem bandComp_cons (Ω : M.PRow →ₗ[L.K] M.PRow) (Ωs : List (M.PRow →ₗ[L.K] M.PRow)) (v : M.PRow) :
    bandComp (Ω :: Ωs) v = Ω (bandComp Ωs v) := rfl

theorem bandComp_nil (v : M.PRow) : bandComp ([] : List (M.PRow →ₗ[L.K] M.PRow)) v = v := rfl

theorem bandInLift_eq : ∀ (tRr : TSel readers) (ρ : H), bandInLift T readers tRr ρ = leftLift T.σ (TSel.letters tRr.reverse) ρ
  | [], ρ => by simp [bandInLift]
  | t :: tRr, ρ => by
      rw [bandInLift, bandInLift_eq tRr]
      simp [TSel.letters, leftLift_append]

/-- The value of a disc at a station does not depend on how its numbers are written. -/
theorem stationRow_tw_congr (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D)
    {tw tw' : TSel readers} (h : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = stationRow ML T mat A readers hreaders ρ D μ tw' hw' c := by
  subst h
  rfl

/-- The selected word of the front of an inner disc lies in the selected word of the front of the wrap. -/
theorem selWord_inner_sub (ρ : H) (a b : Fin n) (i : Fin (readers a)) (j : Fin (readers b)) (tX : TSel readers)
    {V : List (Fin n)} (htX : tX.letters = V) (y : Σ b : Fin R.letters, Fin (R.readerCount b))
    (hy : y ∈ T.selWord readers hreaders tX (leftLift T.σ V (leftLift T.σ [b] ρ))) :
    y ∈ T.selWord readers hreaders ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩])) (leftLift T.σ ([a] ++ (V ++ [b])) ρ) := by
  subst htX
  change y ∈ _ :: T.selWord readers hreaders (tX ++ [⟨b, j⟩]) (T.σ a * leftLift T.σ ([a] ++ (tX.letters ++ [b])) ρ)
  rw [T.selWord_append readers hreaders tX [⟨b, j⟩] _ _ rfl]
  have e : T.σ a * leftLift T.σ ([a] ++ (tX.letters ++ [b])) ρ = leftLift T.σ tX.letters (leftLift T.σ [b] ρ) := by
    rw [← leftLift_append]
    simp [leftLift, wordPerm_append, mul_assoc]
  rw [e]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hy)


set_option maxHeartbeats 1600000 in
/-- **Rule 2 at the last letter of a band.** -/
theorem bandX_stationRow_one (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (x : ι)
    {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc [x] Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc [x] Y) μ)
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (tX : TSel readers) (htX : tX.letters = w)
    (hl : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩])) (leftLift T.σ ([fa x] ++ (w ++ [fb x])) ρ),
      M.isLine y.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [fb x] ρ) (fb x) j] c = some c₂)
    (hw : TSel.letters ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩])) = bandLeftW fa [x] ++ (w ++ bandRightW fb [x])) :
    stationRow ML T mat A readers hreaders ρ (bandX rc [x] Y) μ ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩])) hw c =
      bandStageMap ML T mat A readers hreaders rc x ⟨fa x, i⟩ ⟨fb x, j⟩ ρ w (bandGate1 T act rc ρ x Y μ)
        (Expr.top Y (bandInner rc [x] Y μ)) c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) Y (bandInner rc [x] Y μ) tX htX c₂) :=
  by
  have hR := castSourceLab_castSourceLabInv (bandW_eq fa fb [x]) _ μ.2.2
  have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (Expr.tensor (Expr.id []) (rc x)) (Expr.comp
        (Expr.tensor (Expr.id [fa x]) (Expr.id [fb x]) : Expr S [fa x, fb x] ([fa x] ++ ([] ++ [fb x])))
        (Expr.tensor (Expr.id (S := S) [fa x]) (Expr.tensor Y (Expr.id [fb x])))))
      (μ.1, μ.2.1, castSourceLabInv (bandW_eq fa fb [x]) _ μ.2.2) := by
    refine ⟨hc.1, ?_, ?_⟩
    · exact (castSourceLab_consistent_iff ρ (bandW_eq fa fb [x]) _
        (castSourceLabInv (bandW_eq fa fb [x]) _ μ.2.2)).mp (by rw [hR]; exact hc.2.1)
    · have h2 := hc.2.2
      rw [← hR, castSourceLab_top] at h2
      exact h2
  have h := stationRow_assoc_rule2 (ML := ML) (uX := []) hA hT ρ (fa x) (fb x) (Expr.tensor (Expr.id []) (rc x))
    (Expr.tensor (Expr.id [fa x]) (Expr.id [fb x]) : Expr S [fa x, fb x] ([fa x] ++ ([] ++ [fb x]))) Y _ hc' i j tX
    htX hl c c₂ hc₂
  exact h

set_option maxHeartbeats 1600000 in
/-- **Rule 2 at the outer letter of a band of at least two letters.** -/
theorem bandX_stationRow_step (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (x x' : ι)
    (X : List ι) {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc (x :: x' :: X) Y) μ)
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (tX : TSel readers)
    (htX : tX.letters = bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)))
    (hl : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩]))
      (leftLift T.σ ([fa x] ++ ((bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) ++ [fb x])) ρ),
      M.isLine y.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [fb x] ρ) (fb x) j] c = some c₂)
    (hw : TSel.letters ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩])) =
      bandLeftW fa (x :: x' :: X) ++ (w ++ bandRightW fb (x :: x' :: X))) :
    stationRow ML T mat A readers hreaders ρ (bandX rc (x :: x' :: X) Y) μ ([⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩])) hw c =
      bandStageMap ML T mat A readers hreaders rc x ⟨fa x, i⟩ ⟨fb x, j⟩ ρ
        (bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)))
        (bandFull (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ).2.1
        (Expr.top (bandX rc (x' :: X) Y) (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ)) c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) (bandX rc (x' :: X) Y)
          (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ) tX htX c₂) :=
  stationRow_band_step ML hA hT ρ (rc x) (bandCupE rc (x' :: X))
    (Expr.tensor (idsE (bandLeftW fa (x :: x' :: X))) (idsE (bandRightW fb (x :: x' :: X))))
    (Expr.tensor (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))))
    (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))) (idsE (bandRightW fb (x :: x' :: X))) Y
    (bandW_eq fa fb (x :: x' :: X)) (bandW_eq fa fb (x' :: X))
    (natOne_tensor (natOne_idsE _) (natOne_idsE _)) (natOne_tensor (natOne_idsE _) (natOne_idsE _))
    (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) μ hc _ (castSourceLab_castSourceLabInv _ _ _) i j tX htX hl c c₂
    hc₂ hw


theorem leftOf_bandNextStation (ρ : H) (t : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks)
    (h : (M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2] c).isSome) :
    M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2] c =
      some (bandNextStation T readers hreaders ρ t c) := by
  unfold bandNextStation
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv]
  rfl

set_option maxHeartbeats 1600000 in
/-- The regrouped labels of the rest of a band are consistent, at the right lift past the outer dual letter. -/
theorem bandNext_consistent (hA : TwistLaws R A act) (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)}
    (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc (x :: x' :: X) Y) μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [fb x] ρ)
      (bandX rc (x' :: X) Y) (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ) :=
  (bandFLab_consistent hA ρ (rc x) (bandCupE rc (x' :: X))
    (Expr.tensor (idsE (bandLeftW fa (x :: x' :: X))) (idsE (bandRightW fb (x :: x' :: X))))
    (Expr.tensor (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))))
    (idsE (bandLeftW fa (x' :: X))) (idsE (bandRightW fb (x' :: X))) (idsE (bandRightW fb (x :: x' :: X))) Y
    (bandW_eq fa fb (x :: x' :: X)) (bandW_eq fa fb (x' :: X))
    (natOne_tensor (natOne_idsE _) (natOne_idsE _)) (natOne_idsE _) (natOne_idsE _) μ hc _
    (castSourceLab_castSourceLabInv _ _ _)).2.1.2.1.1

set_option maxHeartbeats 3200000 in
/-- **Rule 2 along a band** (Lemma 14.51, applied once for each letter from the outside in): at consistent labels of
the expansion of a wrap by a band `Xs`, the letters of the front being lines and the matchings of the right letters
defined along the way, the value at the station `c` is the composite of the maps `Ω` of the letters (`bandStages`) at
the value of the wrapped disc `Y`, at its labels read off the expansion (`bandInner`), its right lift past the right
letters and the station reached through their matchings. -/
theorem bandX_stationRow (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {w : List (Fin n)}
    (Y : Expr S [] w) (tX : TSel readers) (htX : tX.letters = w) :
    ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers), Xs ≠ [] → tL.letters = bandLeftW fa Xs →
      tRr.letters = Xs.map fb → ∀ (c : Fin M.blocks) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc Xs Y) μ →
      (∀ y ∈ T.selWord readers hreaders (bandFront tL tX tRr)
        (leftLift T.σ (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) ρ), M.isLine y.1) →
      BandChain T readers hreaders tRr ρ c →
      ∀ (hw : (bandFront tL tX tRr).letters = bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)),
      stationRow ML T mat A readers hreaders ρ (bandX rc Xs Y) μ (bandFront tL tX tRr) hw c =
        bandComp (bandStages ML T mat A act readers hreaders rc Y Xs ρ tL tRr c μ)
          (stationRow ML T mat A readers hreaders (bandInLift T readers tRr ρ) Y (bandInner rc Xs Y μ) tX htX
            (bandInStation T readers hreaders tRr ρ c))
  | [], _, _, _, hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [x], ρ, tL, tRr, _, htL, htR, c, μ, hc, hl, hch, hw => by
      rcases tL with _ | ⟨⟨a, i⟩, _ | ⟨_, _⟩⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨⟨b, j⟩, _ | ⟨_, _⟩⟩ <;> simp [TSel.letters] at htR
      subst htL htR
      have hc₂ := leftOf_bandNextStation (T := T) (hreaders := hreaders) (M := M) ρ ⟨fb x, j⟩ c hch.1
      have hf : bandFront [⟨fa x, i⟩] tX [⟨fb x, j⟩] = [⟨fa x, i⟩] ++ (tX ++ [⟨fb x, j⟩]) := rfl
      rw [stationRow_tw_congr ρ _ μ hf hw (by rw [← hf]; exact hw)]
      exact bandX_stationRow_one rc hA hT ρ x Y μ hc i j tX htX hl c _ hc₂ _
  | x :: x' :: X, ρ, tL, tRr, _, htL, htR, c, μ, hc, hl, hch, hw => by
      rcases tL with _ | ⟨⟨a, i⟩, tL⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨⟨b, j⟩, tRr⟩ <;> simp [TSel.letters] at htR
      obtain ⟨rfl, htL⟩ := htL
      obtain ⟨rfl, htR⟩ := htR
      have hc₂ := leftOf_bandNextStation (T := T) (hreaders := hreaders) (M := M) ρ ⟨fb x, j⟩ c hch.1
      have hf : bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr) =
          [⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]) := by
        simp [bandFront]
      have htX' : (bandFront tL tX tRr).letters = bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)) := by
        have hL : TSel.letters tL = bandLeftW fa (x' :: X) := by
          simpa [bandLeftW, TSel.letters] using htL
        have hR : TSel.letters tRr.reverse = bandRightW fb (x' :: X) := by
          rw [bandRightW_eq_reverse]
          simp only [TSel.letters, List.map_reverse] at htR ⊢
          rw [htR]
          rfl
        simp only [bandFront, TSel.letters, List.map_append] at hL hR ⊢
        rw [hL, hR, show List.map Sigma.fst tX = w from htX]
      have hV : bandLeftW fa (x :: x' :: X) ++ (w ++ bandRightW fb (x :: x' :: X)) =
          [fa x] ++ ((bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) ++ [fb x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) ++ [fb x])) ρ),
          M.isLine y.1 := by
        rw [← hf, ← hV]
        exact hl
      rw [stationRow_tw_congr ρ _ μ hf hw (by rw [← hf]; exact hw),
        bandX_stationRow_step rc hA hT ρ x x' X Y μ hc i j _ htX' hl' c _ hc₂,
        bandX_stationRow hA hT Y tX htX (x' :: X) (leftLift T.σ [fb x] ρ) tL tRr (List.cons_ne_nil _ _) htL htR _ _
          (bandNext_consistent rc hA ρ x x' X Y μ hc)
          (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 htX',
        bandInner_bandNext]
      rfl


/-- **The maps `Ω` of the letters of a band are read off their discrete data.** -/
theorem bandMapsOf_stageData {w : List (Fin n)} (Y : Expr S [] w) :
    ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers) (c : Fin M.blocks)
      (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)),
      bandMapsOf ML T mat A readers hreaders rc (w := w) Xs ρ tL tRr c
          (bandStageData (laws := laws) (mat := mat) (A := A) T act readers rc Y Xs ρ tRr μ) =
        bandStages ML T mat A act readers hreaders rc Y Xs ρ tL tRr c μ
  | [], _, _, _, _, _ => rfl
  | [_], _, [], tRr, _, _ => by cases tRr <;> rfl
  | [_], _, _ :: _, [], _, _ => rfl
  | [_], _, _ :: _, _ :: _, _, _ => rfl
  | _ :: _ :: _, _, [], tRr, _, _ => by cases tRr <;> rfl
  | _ :: _ :: _, _, _ :: _, [], _, _ => rfl
  | x :: x' :: X, ρ, s :: tL, t :: tRr, c, μ => by
      show _ :: _ = _ :: _
      rw [bandMapsOf_stageData Y (x' :: X)]

end Rule

end SymPlGH.Paper.StepsDiscs
