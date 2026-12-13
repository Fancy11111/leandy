import Mathlib.Data.Sigma.Order
import Leandy

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

inductive Nonce
  | Nat: ℕ → Nonce
  | Browser (user: ℙ) (b: ℕ): Nonce
  | Page (user: ℙ) (b p: ℕ): Nonce
  | Corr (n: ℕ): Nonce -- does this need to be a nonce?
  | ServerSk (a: ℙ): Nonce -- can this an Server app be merged
  | ServerApp (app: ℙ): Nonce
  | CookieVal (app: ℙ) (user: ℙ): Nonce -- unsure
  -- also maybe needs browser?
 -- do we need multiple server per app?
 -- | ServerApp (app: ℙ) (n: ℕ): Nonce
deriving DecidableEq, Repr

instance NonceInhabited : Inhabited Nonce where default := .Nat 0

namespace Events
  def browser_compromised (a: ℙ) (br: ℕ) : TraceEvent Unit Nonce := .Event ⟨"browser_compromised", [!(); .nonce (.Browser a br)]⟩
  def page_compromised (a: ℙ) (br p: ℕ) : TraceEvent Unit Nonce := .Event ⟨"page_compromised", [!(); .nonce (.Page a br p )]⟩
  def sent_request (a: ℙ) (i: ℕ) (corr: 𝐵! Unit Nonce) : TraceEvent Unit Nonce := .Event ⟨"sent_request", [!(); corr, .nonce (.Browser a i)]⟩
  -- TODO:

  -- TODO
  @[aesop (rule_sets := [protocol]) norm]
  def event_preds (_ : LabelingEnv Unit Nonce) (e: Event Unit Nonce) (tr : 𝑇 Unit Nonce) : Prop :=
    match e.tag with
    | _ => true
end Events

-- TODO:
def Γ : LabelingEnv Unit Nonce := LabelingEnv.from_singles fun
  | .Browser u b => 𝓟 u ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.browser_compromised u b))
  | .Page u b p => 𝓟 u ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.browser_compromised u b)) ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.page_compromised u b p))
  | .ServerApp a => 𝓟 a
  | .CookieVal a u => 𝓟 a ⊔ 𝓟 u -- maybe needs browser as possible leak aswell?
  | _ => 𝓟ub


namespace Nonce
  private def _B : Fin 7 → Type
    | 0 => ℕ | 1 => ℙ × ℕ | 2 => ℙ × ℕ × ℕ | 3 => ℕ | 4 => ℙ | 5 => ℙ × ℙ | 6 => ℙ
  private def transform : Nonce → Sigma _B
    | .Nat n => ⟨0, n⟩ | .Browser u b => ⟨1, ⟨u, b⟩⟩ | .Page u b p => ⟨2, ⟨u, ⟨b, p⟩⟩⟩
    | .Corr n => ⟨3, n⟩ | .ServerApp a => ⟨4, a⟩ | .CookieVal a u => ⟨5, ⟨a, u⟩⟩ | .ServerSk a => ⟨6, a⟩
  instance : LinearOrder Nonce := by
    aapply @LinearOrder.lift' _ _ ?_ transform
    unfold transform; rintro x y h
    cases x <;> cases y <;> cases h <;> trivial
    aapply @Sigma.Lex.linearOrder _ _ _ ?_
    intro i; unfold _B; split <;> exact inferInstance
end Nonce

-- is this necessary? maybe just string?
inductive Scheme
  | Http
  | Https
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Scheme

-- inductive HttpRequest
--   | GET
--   -- Are other methods necessary? For now not, for bulwark oauth model neither
--   -- for a full browser model definitely
--   --| POST (params: sorry)
--   --| PUT
--   --| DELETE
-- deriving DecidableEq, Repr, Inhabited
-- derive_parsable (Unit, Nonce) for HttpRequest

parsable structure Origin using Unit Nonce with discriminant origin_disc := "origin" where
  protocol: String,
  host: ℙ,
  debug: Option Unit -- why does this fix parsable?

  -- Very unsure about how to model params
  -- protocol: Scheme,  unsure
parsable structure Uri using Unit Nonce with discriminant uri_disc := "uri" where
  origin: Origin,
  path: String,
  params: Option (𝐵! Unit Nonce)

parsable structure Cookie using Unit Nonce where
  domain   : ℙ,
  path     : String,
  value    : 𝐵! Unit Nonce,
  httpOnly : Option Unit, -- bool workaround
  secure   : Option Unit


-- == user -> browser ==

parsable structure PageClick using Unit Nonce with discriminant page_click_disc := "page-click" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  uri  : Uri,
  method : String

parsable structure BrowserRequest using Unit Nonce with discriminant browser_request_disc := "browser-request" where
  corr : 𝐵! Unit Nonce,
  uri  : Uri,
  method : String


parsable structure NewPage using Unit Nonce with discriminant new_page_disc := "new-page" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  uri  : Uri,
  data : 𝐵! Unit Nonce


-- browser <-> server

parsable structure HttpRequest using Unit Nonce with discriminant http_request_disc := "http-request" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  method : String,
  uri  : Uri,
  data : Option (𝐵! Unit Nonce)

parsable structure HttpResponse using Unit Nonce with discriminant http_response_disc := "http-response" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  status : ℕ,
  data : Option (𝐵! Unit Nonce),
  cookies : List Cookie


-- server <-> app


-- state
section state

  parsable structure PendingCall using Unit Nonce where
    corr   : 𝐵! Unit Nonce,
    serverCorr: 𝐵! Unit Nonce,
    uri    : Uri,
    method : String

  parsable structure Session using Unit Nonce where
    cookie : 𝐵! Unit Nonce,
    user   : ℙ

  parsable structure UserState using Unit Nonce where
    pending : Option (PendingCall)


  parsable structure CookieEntry using Unit Nonce where
    origin : Origin,
    path   : String,
    cookie : Cookie

  abbrev CookieJar := List CookieEntry

  def rootPath : String := "/"

  def CookieJar.lookup (jar : CookieJar) (o : Origin) (p : String) : Option Cookie :=
    (jar.find? (fun e => e.origin = o && e.path = p)).map (·.cookie)

  def CookieJar.outgoing (jar : CookieJar) (uri: Uri) : List Cookie :=
    [rootPath, uri.path].filterMap (CookieJar.lookup jar uri.origin)

  def CookieJar.insert (jar : CookieJar) (o : Origin) (p : String) (c : Cookie) : CookieJar :=
    { origin := o, path := p, cookie := c } :: jar.filter (fun e => !(e.origin = o && e.path = p))

  parsable structure BrowserState using Unit Nonce where
    pending : Option (PendingCall),
    cookies: CookieJar

  parsable structure ServerState using Unit Nonce where
    pending : Option (PendingCall)

  parsable structure AppState using Unit Nonce where
    pending : Option (PendingCall)


  inductive State
    | User    (u : ℙ) (s : UserState)
    | Browser (u : ℙ) (b : ℕ) (s : BrowserState)
    | Server  (a : ℙ) (s : ServerState)
    | App     (a : ℙ) (s : AppState)
    | Null
  deriving Repr, DecidableEq
  derive_parsable (Unit, Nonce) for State

  instance : Inhabited State where default := .Null

  -- TODO
  @[simp, aesop (rule_sets := [protocol]) norm]
  instance instHasValid: Crypto.HasValid Unit Nonce State where
    valid Γ | _, _ => True

    valid_monotone Γ := by
      sorry

  @[simp, aesop (rule_sets := [protocol]) norm]
  instance instUserPreds : Crypto.UserPreds Unit Nonce where
    u_state := State
    u_valid_event := Events.event_preds
    u_valid_event_monotone Γ := sorry
end state

@[simp, aesop (rule_sets := [protocol]) norm]
instance : Inhabited (Crypto.UserPreds.u_state Unit Nonce) := ⟨.Null⟩


section protocol

def serverSk (a: ℙ) := BytesEq.key () .ADecK $ BytesEq.nonce $ Nonce.ServerSk a
def serverPk (a: ℙ) := BytesEq.key () .ADecK (serverSk a)

def symK (n: Nonce) := BytesEq.key () .SymEnc $ BytesEq.nonce n

open Parsing.Parsable
def user_open_page (u: ℙ) : exchange Unit Nonce := λ n _ _ _ st ↦ Atom.fromOption do
  let .Null := st | return default
  --let request := (BrowserRequest.mk  ("login") { protocol := "https", host := u, path := "/", params := none, data := none } "GET")
  let origin: Origin := { protocol := "https", host := u, debug := none }
  let request := serialize (BrowserRequest.mk (⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩) { origin, path := "/", params := none } "GET")
  return {
      message := .fail,
      chan := .Browser u n,
      priv_message := request,
      state := .User u { pending := some (PendingCall.mk (⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩) { origin, path := "/", params := none } "GET") },
      events := [Events.sent_request u n ( ⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩)]
    }

parsable structure BrowserHttpRequest using Unit Nonce with discriminant browser_http_request_disc := "browswer-http-request" where
  browser: ℕ,
  origin: Origin,
  key: 𝐵! Unit Nonce,
  request: 𝐵! Unit Nonce

parsable structure Headers using Unit Nonce with discriminant headers_disc := "headers" where
  uri: Uri,
  cookies: List Cookie

parsable structure HttpRequestV2 using Unit Nonce with discriminant http_request_v2_disc := "http-request-v2" where
  uri: Uri,
  headers: Headers,
  data: Option (𝐵! Unit Nonce)

def browser_forward (u: ℙ) (b: ℕ) : exchange Unit Nonce := λ n _ chanIn privInput st ↦ Atom.fromOption do
  let .Browser u' b' st := st | return default
  if chanIn = .Browser u b ∧ u = u' ∧ b = b' ∧ st.pending.isNone then
    let request := do_parse privInput as BrowserRequest
    match request with
    | some r =>
      let http_request := serialize (HttpRequestV2.mk r.uri { uri := r.uri, cookies := st.cookies.outgoing r.uri } none)
      let serverCorr: Nonce := Nonce.Corr n
      let serverCorrB: 𝐵! Unit Nonce := ⟨BytesEq.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩
      let request := (b, r.uri.origin, BytesEq.asenc () (serverCorrB.val), (serverSk r.uri.origin.host), (r.uri, (r.uri, st.cookies.outgoing r.uri)))
      let state := State.Browser u b { pending := some (PendingCall.mk r.corr serverCorrB r.uri r.method), cookies := st.cookies }
      let message := serialize (BrowserHttpRequest.mk b r.uri.origin (⟨(BytesEq.asenc () serverCorrB (serverSk r.uri.origin.host)), sorry⟩) (⟨BytesEq.symenc () http_request (symK serverCorr), sorry⟩) )
      return {
        message,
        state := state,
        events := []
      }
    | none => return default
  else return default
end protocol
