import Extraction

/-! Finite statistical experiments. An old transcript may have hidden coins.
The current payload may depend on them and on the new public description,
but not on the independent new secret. A prefix can retain auxiliary data. -/
set_option autoImplicit false
noncomputable section
namespace Privacy
open Finset Extraction

variable {A C D H X Y : Type}
variable [Fintype C] [Fintype D] [Fintype H] [Fintype X] [Fintype Y]

def avg (f : C → ℝ) := (∑ c, f c) / cardR C
def unitTest (f : A → ℝ) := ∀ a, 0 ≤ f a ∧ f a ≤ 1
def close (p : C → A) (q : D → A) (e : ℝ) :=
  ∀ T : A → ℝ, unitTest T → |avg (T ∘ p) - avg (T ∘ q)| ≤ e

theorem average_const [Nonempty C] (b : ℝ) : avg (fun _ : C => b) = b := by
  have z : (Fintype.card C : ℝ) ≠ 0 := by positivity
  simp [avg,cardR,mul_div_cancel_left₀ b z]

theorem average_le {f g : C → ℝ} (h : ∀ c, f c ≤ g c) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun c _ => h c) (by unfold cardR; positivity)

theorem unit_avg [Nonempty C] {f : C → ℝ} (h : unitTest f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  exact ⟨(average_const (C:=C) 0) ▸ average_le (f:=fun _ => 0) (fun c => (h c).1),
    (average_le (g:=fun _ => 1) (fun c => (h c).2)).trans_eq (average_const (C:=C) 1)⟩

theorem average_gap [Nonempty C] {f g : C → ℝ} {e : ℝ} (h : ∀ c, |f c - g c| ≤ e) :
    |avg f - avg g| ≤ e := by
  rw [abs_sub_le_iff]
  have go (u v : C → ℝ) (le : ∀ c, u c - v c ≤ e) : avg u - avg v ≤ e := by
    rw [show avg u - avg v = avg (fun c => u c - v c) by
          simp only [avg,← sub_div,sum_sub_distrib]]
    exact (average_le (g:=fun _ => e) le).trans_eq (average_const (C:=C) e)
  exact ⟨go _ _ (fun c => (abs_sub_le_iff.mp (h c)).1),
    go _ _ (fun c => (abs_sub_le_iff.mp (h c)).2)⟩

theorem nested (f : C × D → ℝ) :
    avg f = avg (fun c => avg (fun d => f (c,d))) := by
  simp only [avg,cardR,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul,mul_inv_rev]
  ring

theorem post {B : Type} {p : C → A} {q : D → A} {e : ℝ}
    (h : close p q e) (f : A → B) : close (f ∘ p) (f ∘ q) e := by
  intro T hT
  exact h (T ∘ f) (fun x => hT (f x))

theorem triangle {B : Type} [Fintype B] {p : C → A} {q : D → A}
    {r : B → A} {e d : ℝ} (h : close p q e) (g : close r q d) : close p r (e+d) := by
  intro T hT
  apply (abs_sub_le _ (avg (T ∘ q)) _).trans
  rw [abs_sub_comm (avg (T ∘ q)) (avg (T ∘ r))]
  exact add_le_add (h T hT) (g T hT)

variable [Nonempty H] [Nonempty X] [Nonempty Y] [AddCommGroup Y]

def real (P : H → X → Y) (c : H × X) := (c.1,P c.1 c.2)
def extend (p : C → A) (P : H → X → Y) (a : C → H → Y)
    (z : C × H × X) := (p z.1,z.2.1,a z.1 z.2.1 + P z.2.1 z.2.2)
def ideal (p : D → A) (z : D × H × Y) := (p z.1,z.2)

omit [Nonempty H] [Nonempty X] [Nonempty Y] [Fintype H] [Fintype X] [Fintype Y] in
theorem correct {V : Type} (D₀ : Y → V) (payload pad : Y) :
    D₀ (payload + pad - pad) = D₀ payload := by simp

omit [Nonempty H] [Nonempty X] [Nonempty Y] [Fintype X] in
theorem shift (T : H × Y → ℝ) (a : H → Y) :
    avg (fun z : H × Y => T (z.1,a z.1 + z.2)) = avg T := by
  rw [nested,nested T]
  congr 1
  funext h
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft (a h)) _ _ (fun _ => rfl)

omit [Nonempty X] in
theorem step [Nonempty C] (p : C → A) (q : D → A) (P : H → X → Y)
    (a : C → H → Y) {d e : ℝ} (old : close p q d) (pad : close (real P) id e) :
    close (extend p P a) (ideal (H:=H) (Y:=Y) q) (e+d) := by
  intro T ht
  let U (b : A) := avg (fun z : H × Y => T (b,z))
  have hu : unitTest U := fun b => unit_avg (fun z => ht (b,z))
  rw [nested,nested (T ∘ ideal q)]
  apply (abs_sub_le _ (avg (U ∘ p)) _).trans
  refine add_le_add (average_gap ?_) (old U hu)
  intro c
  have g := pad (fun z => T (p c,z.1,a c z.1 + z.2)) (fun z => ht _)
  have s := shift (fun z : H × Y => T (p c,z)) (a c)
  change |avg (fun z : H × X => T (p c,z.1,a c z.1 + P z.1 z.2)) -
    avg (fun z : H × Y => T (p c,z.1,a c z.1 + z.2))| ≤ e at g
  change avg (fun z : H × Y => T (p c,z.1,a c z.1 + z.2)) = U (p c) at s
  rw [s] at g
  exact g

omit [Nonempty H] [Nonempty X] [Nonempty Y] [AddCommGroup Y] in
theorem permutation (P : H → X → Y) (per : ∀ h, Function.Bijective (P h)) :
    close (real P) id 0 := by
  intro T _
  rw [nested,nested (T ∘ id)]
  have hh (h : H) : avg (fun x => T (real P (h,x))) = avg (fun y => T (h,y)) := by
    let E := Equiv.ofBijective (P h) (per h)
    unfold avg cardR
    rw [Fintype.card_congr E]
    congr 1
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  simp only [Function.comp_apply,hh,id_eq,sub_self,abs_zero,le_refl]

section TV
variable [DecidableEq Y]
omit [Nonempty H] [Nonempty X] [Nonempty Y] [Fintype H] [AddCommGroup Y] in
theorem centered (P : H → X → Y) (T : H × Y → ℝ) (h : H) :
    (∑ y, diff P h y * (2*T (h,y)-1)) =
      2 * cardR Y * (∑ x, T (h,P h x)) - 2 * cardR X * ∑ y, T (h,y) := by
  have w : (∑ y, count P h y * T (h,y)) = ∑ x, T (h,P h x) := by
    simp only [count,sum_mul]
    rw [sum_comm]
    simp [hit]
  have dist (y : Y) : diff P h y * (2*T (h,y)-1) =
      2 * cardR Y * (count P h y * T (h,y)) - 2 * cardR X * T (h,y) -
      cardR Y * count P h y + cardR X := by unfold diff; ring
  simp only [dist,sum_add_distrib,sum_sub_distrib,← mul_sum,w,first,
    sum_const,card_univ,nsmul_eq_mul]
  unfold cardR
  ring

omit [AddCommGroup Y] in
theorem tv_gap (P : H → X → Y) : close (real P) id (tv P) := by
  intro T ht
  have e : (∑ h, ∑ y, diff P h y * (2*T (h,y)-1)) =
        2 * cardR Y * (∑ h, ∑ x, T (h,P h x)) -
        2 * cardR X * (∑ h, ∑ y, T (h,y)) := by
    simp only [centered,sum_sub_distrib,← mul_sum]
  have gap : |2 * cardR Y * (∑ h, ∑ x, T (h,P h x)) -
        2 * cardR X * (∑ h, ∑ y, T (h,y))| ≤ ∑ h, ∑ y, |diff P h y| := by
    rw [← e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    have b : |2*T (h,y)-1| ≤ 1 := by
      obtain ⟨l,r⟩ := ht (h,y)
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right (abs_nonneg _) b
  have hx : 0 < cardR X := by unfold cardR; positivity
  have hy : 0 < cardR Y := by unfold cardR; positivity
  have hh : 0 < cardR H := by unfold cardR; positivity
  have prod (M : Type) [Fintype M] : cardR (H × M) = cardR H * cardR M := by
    simp [cardR,Fintype.card_prod]
  simp only [avg,tv,Fintype.sum_prod_type,Function.comp_apply,id_eq,real,prod]
  rw [show (∑ h, ∑ x, T (h,P h x)) / (cardR H * cardR X) -
        (∑ h, ∑ y, T (h,y)) / (cardR H * cardR Y) =
        (2 * cardR Y * (∑ h, ∑ x, T (h,P h x)) -
        2 * cardR X * (∑ h, ∑ y, T (h,y))) / (2 * cardR H * cardR X * cardR Y)
        by field_simp,abs_div,abs_of_pos (by positivity : 0 < 2 * cardR H * cardR X * cardR Y)]
  exact div_le_div_of_nonneg_right gap (by positivity)
end TV

section Challenge
variable [Nonempty D]
def base (r : D → A) (w : D × H × X) := (w.2.1,w.2.2,r w.1)
def view (P : H → X → Y) (choose : H → A → Y) (u : H × X × A) :=
  (u.2.2,u.1,choose u.1 u.2.2 + P u.1 u.2.1)

omit [Nonempty X] in
theorem challenge (P : H → X → Y) (p : C → H × X × A) (r : D → A)
    (choose : H → A → Y) {d e : ℝ} (old : close p (base r) d)
    (pad : close (real P) id e) :
    close (view P choose ∘ p) (ideal (H:=H) (Y:=Y) r) (d+e) := by
  have start : close r r 0 := by intro T _; simp
  have g := step r r P (fun w h => choose h (r w)) start pad
  rw [add_zero] at g
  intro T ht
  apply (abs_sub_le _ (avg (T ∘ view P choose ∘ base r)) _).trans
  exact add_le_add (post old (view P choose) T ht) (g T ht)

omit [Nonempty X] in
theorem two_worlds (P : H → X → Y) (p : C → H × X × A) (r : D → A)
    (left right : H → A → Y) {d e : ℝ} (old : close p (base r) d)
    (pad : close (real P) id e) :
    close (view P left ∘ p) (view P right ∘ p) (2 * (d+e)) := by
  rw [two_mul]
  exact triangle (challenge P p r left old pad) (challenge P p r right old pad)
end Challenge

#print axioms correct
#print axioms two_worlds
#print axioms permutation
#print axioms step
#print axioms triangle
#print axioms tv_gap
end Privacy
