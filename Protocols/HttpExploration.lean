import Mathlib.Data.Sigma.Order
import Leandy

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open Parsing Parsable ValidParsable HasValidPublic

inductive Nonce
  | Nat: ℕ → Nonce
  | Browser (user browser: ℙ): Nonce
  | Page (user browser: ℙ) (p: ℕ): Nonce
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
  variables (user browser app sender: ℙ) (p: ℕ) (corr: 𝐵! Unit Nonce)
  abbrev browser_compromised : TraceEvent Unit Nonce := .Event ⟨"browser_compromised", [!(); .nonce (.Browser user browser)]⟩
  abbrev page_compromised  : TraceEvent Unit Nonce := .Event ⟨"page_compromised", [!(); .nonce (.Page user browser p )]⟩
  abbrev sent_request : TraceEvent Unit Nonce := .Event ⟨"sent_request", [!(); corr, .nonce (.Browser user browser)]⟩
  abbrev network_request : TraceEvent Unit Nonce := .Event ⟨"network_request", [!(); corr, .princ sender, .princ app]⟩
  abbrev network_response : TraceEvent Unit Nonce := .Event ⟨"network_response", [!(); corr, .princ sender, .princ app]⟩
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
    | 0 => ℕ | 1 => ℙ × ℙ | 2 => ℙ × ℙ × ℕ | 3 => ℕ | 4 => ℙ | 5 => ℙ × ℙ | 6 => ℙ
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

instance [DecidableEq α] [DecidableEq η] [Parameter α] : HasValidPublic α η Scheme where
  is_valid_public | Γ, .Http, tr => is_valid_public Γ "http" tr
                  | Γ, .Https, tr => is_valid_public Γ "https" tr
  is_valid_public_monotone | _, _, _, _ ,_ ,_  => by simp_all; split <;> simp

instance [DecidableEq α] [DecidableEq η] [Parameter α]: NotFailParsable α η Scheme where
  serialize | .Http => "http" | .Https => "https"
  parse x := match x.const_1 with
  | some (.BitString "http" ) => some .Http
  | some (.BitString "https" ) => some .Https
  | _ => none
  sound := by rintro (_|_) <;> simp
  serialize_not_fail := by rintro (_|_) <;> simp
  parse_fail := by simp

instance [DecidableEq α] [DecidableEq η] [Parameter α] [cp: Crypto.CryptoPreds α η] : ValidParsable α η (𝐵 α η) Scheme where
  valid_serialize := by
    rintro _ _ (_|_) _ <;> prove_is_valid_public
  valid_parse := by
    rintro _ _ (_|_) _ ; intros; simp; split <;> simp


inductive HttpMethod
  | GET
  | POST
  | PUT
  | DELETE
deriving DecidableEq, Repr, Inhabited

instance [DecidableEq α] [DecidableEq η] [Parameter α] : HasValidPublic α η HttpMethod where
  is_valid_public | Γ, .GET, tr => is_valid_public Γ "GET" tr
                  | Γ, .POST, tr => is_valid_public Γ "POST" tr
                  | Γ, .PUT, tr => is_valid_public Γ "PUT" tr
                  | Γ, .DELETE, tr => is_valid_public Γ "DELETE" tr
  is_valid_public_monotone | _, _, _, _ ,_ ,_  => by simp; split <;> simp

instance [DecidableEq α] [DecidableEq η] [Parameter α]: NotFailParsable α η HttpMethod where
  serialize | .GET => "GET" | .POST => "POST" | .PUT => "PUT" | .DELETE => "DELETE"
  parse x := match x.const_1 with
  | some (.BitString "GET" ) => some .GET
  | some (.BitString "POST" ) => some .POST
  | some (.BitString "PUT" ) => some .PUT
  | some (.BitString "DELETE" ) => some .DELETE
  | _ => none
  sound := by rintro (_|_) <;> simp
  serialize_not_fail := by rintro (_|_) <;> simp
  parse_fail := by simp

instance [DecidableEq α] [DecidableEq η] [Parameter α] [cp: Crypto.CryptoPreds α η] : ValidParsable α η (𝐵 α η) HttpMethod where
  valid_serialize := by
    rintro _ _ (_|_) _ <;> prove_is_valid_public
  valid_parse := by
    rintro _ _ (_|_) _ ; intros; simp; split <;> simp

inductive HttpResponseCode
  | Ok
  | Error
  | Redirect
deriving DecidableEq, Repr, Inhabited

instance [DecidableEq α] [DecidableEq η] [Parameter α] : HasValidPublic α η HttpResponseCode where
  is_valid_public | Γ, .Ok, tr => is_valid_public Γ "ok" tr
                  | Γ, .Error, tr => is_valid_public Γ "error" tr
                  | Γ, .Redirect, tr => is_valid_public Γ "redirect" tr
  is_valid_public_monotone | _, _, _, _ ,_ ,_  => by simp; split <;> simp

instance [DecidableEq α] [DecidableEq η] [Parameter α]: NotFailParsable α η HttpResponseCode where
  serialize | .Ok => "ok" | .Error => "error" | .Redirect => "redirect"
  parse x := match x.const_1 with
  | some (.BitString "ok" ) => some .Ok
  | some (.BitString "error" ) => some .Error
  | some (.BitString "redirect" ) => some .Redirect
  | _ => none
  sound := by rintro (_|_) <;> simp
  serialize_not_fail := by rintro (_|_) <;> simp
  parse_fail := by simp

instance [DecidableEq α] [DecidableEq η] [Parameter α] [cp: Crypto.CryptoPreds α η] : ValidParsable α η (𝐵 α η) HttpResponseCode where
  valid_serialize := by
    rintro _ _ (_|_) _ <;> prove_is_valid_public
  valid_parse := by
    rintro _ _ (_|_) _ ; intros; simp; split <;> simp

inductive RefererPolicy
  | NoReferer
  | ROrigin
  | SameOrigin
  | UnsafeUrl
deriving DecidableEq, Repr, Inhabited

instance [DecidableEq α] [DecidableEq η] [Parameter α] : HasValidPublic α η RefererPolicy where
  is_valid_public | Γ, .NoReferer, tr => is_valid_public Γ "no-referrer" tr
                  | Γ, .ROrigin, tr => is_valid_public Γ "origin" tr
                  | Γ, .SameOrigin, tr => is_valid_public Γ "same-origin" tr
                  | Γ, .UnsafeUrl, tr => is_valid_public Γ "unsafe-url" tr
  is_valid_public_monotone | _, _, _, _ ,_ ,_  => by simp; split <;> simp

instance [DecidableEq α] [DecidableEq η] [Parameter α]: NotFailParsable α η RefererPolicy where
  serialize | .NoReferer => "no-referrer" | .ROrigin => "origin" | .SameOrigin => "same-origin" | .UnsafeUrl => "unsafe-url"
  parse x := match x.const_1 with
  | some (.BitString "no-referrer" ) => some .NoReferer
  | some (.BitString "origin" ) => some .ROrigin
  | some (.BitString "same-origin" ) => some .SameOrigin
  | some (.BitString "unsafe-url" ) => some .UnsafeUrl
  | _ => none
  sound := by rintro (_|_) <;> simp
  serialize_not_fail := by rintro (_|_) <;> simp
  parse_fail := by simp

instance [DecidableEq α] [DecidableEq η] [Parameter α] [cp: Crypto.CryptoPreds α η] : ValidParsable α η (𝐵 α η) RefererPolicy where
  valid_serialize := by
    rintro _ _ (_|_) _ <;> prove_is_valid_public
  valid_parse := by
    rintro _ _ (_|_) _ ; intros; simp; split <;> simp

parsable structure Origin using Unit Nonce with discriminant origin_disc := "origin" where
  protocol: Scheme,
  host: ℙ,
  debug: Option Unit -- why does this fix parsable?

  -- Very unsure about how to model params
  -- protocol: Scheme,  unsure
parsable structure Uri using Unit Nonce with discriminant uri_disc := "uri" where
  origin: Origin,
  path: String,
  params: Option (𝐵! Unit Nonce)

def Uri.protocol (u: Uri) := u.origin.protocol
def Uri.host (u: Uri) := u.origin.host

-- TODO: what should the cookie value be? how should the nonce be constructed to allow for interesting queries
parsable structure Cookie using Unit Nonce where
  domain   : ℙ,
  path     : String,
  value    : 𝐵! Unit Nonce,
  httpOnly : Option Unit, -- bool workaround
  secure   : Option Unit

def Cookie.isHttpOnly (c: Cookie) : Bool := c.httpOnly.isSome
def Cookie.isSecure (c: Cookie) : Bool := c.secure.isSome




-- state
section state


  parsable structure PendingCallUser using Unit Nonce where
    corr   : 𝐵! Unit Nonce,
    uri    : Uri,
    method : HttpMethod

  parsable structure PendingCallBrowser using Unit Nonce where
    corr   : 𝐵! Unit Nonce,
    serverCorr: 𝐵! Unit Nonce,
    uri    : Uri,
    method : HttpMethod,
    page: Option (𝐵! Unit Nonce),
    refUri: Option (𝐵! Unit Nonce)

  parsable structure PendingCallServer using Unit Nonce where
    corr   : 𝐵! Unit Nonce,
    serverCorr: 𝐵! Unit Nonce,
    uri    : Uri,
    method : HttpMethod,
    browser: ℙ

  parsable structure Session using Unit Nonce where
    cookie : 𝐵! Unit Nonce,
    user   : ℙ

  parsable structure UserState using Unit Nonce where
    pending : Option (PendingCallUser)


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

  parsable structure PageEntry using Unit Nonce where
    p : 𝐵! Unit Nonce,
    origin: Origin,
    path: String,
    uri : Uri,
    referrerPolicy : RefererPolicy

  abbrev Pages := List PageEntry

  parsable structure BrowserState using Unit Nonce where
    pending : Option (PendingCallBrowser),
    cookies: CookieJar,
    pages: Pages

  parsable structure ServerState using Unit Nonce where
    pending : Option (PendingCallServer)

  parsable structure AppState using Unit Nonce where
    appSpecific: 𝐵! Unit Nonce -- depending on the app, needs to parse in exchange


  inductive State
    | User    (u : ℙ) (s : UserState)
    | Browser (u b : ℙ) (s : BrowserState)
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
def serverPk (a: ℙ) := BytesEq.key () .AEncK (serverSk a)

def symK (n: Nonce) := BytesEq.key () .SymEnc $ BytesEq.nonce n

@[simp]
lemma server_sk_not_fail : (serverSk a) ≠ .fail (α:=Unit) (η:=Nonce) := by simp[serverSk]

@[simp]
lemma server_pk_not_fail : (serverPk a) ≠ .fail (α:=Unit) (η:=Nonce) := by simp[serverPk]

@[simp]
lemma symK_not_fail : (symK n) ≠ .fail (α:=Unit) (η:=Nonce) := by simp[symK]

@[simp]
lemma server_pk_is_aenck : serverPk a = (BytesEq.key () .AEncK $ serverSk a) := by simp[serverPk, serverSk]

@[simp]
lemma server_sk_is_adeck : serverSk a = (BytesEq.key () .ADecK $ BytesEq.nonce (Nonce.ServerSk a)) := by simp[serverSk]

@[simp]
lemma symK_is_symenc : symK n = (BytesEq.key () .SymEnc $ BytesEq.nonce n) := by simp[symK]

def encForServer (m: 𝐵! Unit Nonce) (a: ℙ)  : 𝐵! Unit Nonce := ⟨BytesEq.asenc () m (serverPk a), by simp[serverPk]⟩
def decForServer (m: 𝐵! Unit Nonce)  (a: ℙ) : Option (𝐵! Unit Nonce) := do
  do_parse (BytesEq.adec () m (serverSk a)) as (𝐵! Unit Nonce)
def symEnc (m: 𝐵! Unit Nonce) (n: Nonce)  : 𝐵! Unit Nonce := ⟨BytesEq.symenc () m (symK n), by simp⟩
def symEncB (m: 𝐵! Unit Nonce) (k: 𝐵! Unit Nonce)  : Option (𝐵! Unit Nonce) := do
  let b: 𝐵 Unit Nonce := BytesEq.symenc () m k
  do_parse (b) as (𝐵! Unit Nonce)
def symDec (m: 𝐵! Unit Nonce) (k: 𝐵 Unit Nonce)  : 𝐵 Unit Nonce := BytesEq.symdec () m (k)

parsable structure OpenPageRequest using Unit Nonce with discriminant browser_request_disc := "open-page-request" where
  corr : 𝐵! Unit Nonce,
  uri  : Uri,
  method : HttpMethod

def user_open_page (u b: ℙ) : exchange Unit Nonce := λ n _ _ _ st ↦ Atom.fromOption do
  let .User u' st := st | return default
  if u = u' ∧ st.pending.isNone then
  -- let request := (BrowserRequest.mk  ("login") { protocol := "https", host := u, path := "/", params := none, data := none } "GET")
    let origin: Origin := { protocol := .Https, host := u, debug := none }
    let uri: Uri := { origin, path := "/", params := none }
    let request := serialize (OpenPageRequest.mk (⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩) { origin, path := "/", params := none } .GET)
    return {
        message := .fail,
        chan := .Browser u b,
        priv_message := request,
        state := .User u { pending := some (PendingCallUser.mk (⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩) uri .GET) },
        events := [Events.sent_request u b ( ⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩)]
      }
  else return default


parsable structure NetworkHttpRequest using Unit Nonce with discriminant network_http_request_disc := "network-http-request" where
  sender: ℙ,
  origin: Origin,
  key: 𝐵! Unit Nonce,
  request: 𝐵! Unit Nonce

parsable structure Headers using Unit Nonce with discriminant headers_disc := "headers" where
  uri: Uri,
  cookies: List Cookie

parsable structure HttpRequest using Unit Nonce with discriminant http_request_disc := "http-request" where
  uri: Uri,
  headers: Headers,
  method: HttpMethod,
  data: Option (𝐵! Unit Nonce)

def browser_forward (u b: ℙ) : exchange Unit Nonce := λ n _ chanIn privInput st ↦ Atom.fromOption do
  let .Browser u' b' st := st | return default
  if chanIn = .Browser u b ∧ u = u' ∧ b = b' ∧ st.pending.isNone then
    let r <- do_parse privInput as OpenPageRequest
    let http_request: 𝑩 Unit Nonce := ⟨serialize (HttpRequest.mk r.uri { uri := r.uri, cookies := st.cookies.outgoing r.uri } r.method none), by simp ⟩
    let serverCorr: Nonce := Nonce.Corr n
    let serverCorrB: 𝑩 Unit Nonce := ⟨BytesEq.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩
    let state := State.Browser u b { pending := some (PendingCallBrowser.mk r.corr serverCorrB r.uri r.method none none), cookies := st.cookies, pages := st.pages }
    let message: 𝐵 Unit Nonce := serialize (NetworkHttpRequest.mk b r.uri.origin (encForServer serverCorrB r.uri.origin.host) (symEnc http_request serverCorr))
    return {
      message,
      state := state,
      events := [] -- TODO:
    }
  else return default

parsable structure ServerRequest using Unit Nonce with discriminant server_message_disc := "server-message" where
  corr: 𝐵! Unit Nonce,
  request: HttpRequest

def getNonFailOption (m: 𝐵 Unit Nonce) : Option (𝐵! Unit Nonce) := do
  let m' <- do_parse m as (𝐵! Unit Nonce)
  return m'

def server_forward (a: ℙ) : exchange Unit Nonce := λ n input _ _ st ↦ Atom.fromOption do
  let .Server a' st := st | return default
  if a = a' ∧ st.pending.isNone then
    let request <- do_parse input as NetworkHttpRequest
    let symK <- decForServer request.key a
    let http_request <- do_parse (symDec request.request symK) as HttpRequest
    if request.origin.host = a then
      let corr := Nonce.Corr n
      let corrB: 𝑩 Unit Nonce := ⟨BytesEq.nonce corr, BytesEq.nonce_fail _⟩
      let new_request := ServerRequest.mk corrB http_request
      return {
        chan := Nonce.ServerApp a,
        priv_message := serialize new_request,
        state := .Server a { pending := some (PendingCallServer.mk symK corrB http_request.uri http_request.method request.sender) },
        events := [] -- TODO:
      }
    return default
  else return default


-- OAUTH SPECIFIC

def loginPath := "/login"
def callbackpath := "/callback"
def oauthpath := "/dialog/oauth"
def tokenpath := "/oauth/access_token"

/-- pv `reduri = uri(https(), h, callbackpath(), nullParams())` -/
def redirectUriOf (a : ℙ) : Uri :=
  { origin := { protocol := .Https, host := a, debug := none }, path := callbackpath, params := none }

/-- pv `uri(https(), fb, oauthpath(), codereqparams(..))` -/
def idpUri (fb : ℙ) (params : 𝐵! Unit Nonce) : Uri := { origin := { protocol := .Https, host := fb, debug := none }, path := oauthpath, params := some params }

/-- pv `uri(https(), fb, tokenpath(), tokenreqparams(..))` -/
def tokenUri (fb : ℙ) (params : 𝐵! Unit Nonce) : Uri :=
  { origin := { protocol := .Https, host := fb, debug := none }, path := tokenpath, params := some params }


abbrev SessionCookie := (Cookie × 𝐵! Unit Nonce)

parsable structure RPSession using Unit Nonce with discriminant rp_session_disc := "rp-session" where
  session : SessionCookie,
  state   : 𝐵! Unit Nonce

abbrev RPSessions := List RPSession

def RPSessions.insert (rs : RPSessions) (cp : SessionCookie) (state : 𝐵! Unit Nonce) : RPSessions :=
  { session := cp, state := state } :: rs

/-- ProVerif `get RPSessions(=cp, =state)` -/
def RPSessions.lookup (rs : RPSessions) (cp : SessionCookie) (state : 𝐵! Unit Nonce) : Option RPSession :=
  rs.find? (fun e => decide (e.session = cp) && decide (e.state = state))

/-- cookie pair -> all outstanding states (what `session_start` on `/login` keys on) -/
def RPSessions.statesFor (rs : RPSessions) (cp : SessionCookie) : List (𝐵! Unit Nonce) :=
  rs.filterMap (fun e => if e.session = cp then some e.state else none)

parsable structure RPAppState using Unit Nonce with discriminant rp_app_state_disc := "rp-app-state" where
  rpSessions : RPSessions,
  pendingTokenCall: Option (𝐵! Unit Nonce)

parsable structure CodeReqParams using Unit Nonce with discriminant code_req_params_disc := "code-req-params" where
  clientId    : ℙ,
  redirectUri : Uri,
  state       : 𝐵! Unit Nonce

parsable structure CodeResParams using Unit Nonce with discriminant code_res_params_disc := "code-res-params" where
  code  : 𝐵! Unit Nonce,
  state : 𝐵! Unit Nonce

parsable structure TokenReqParams using Unit Nonce with discriminant token_req_params_disc := "token-req-params" where
  clientId     : ℙ,
  redirectUri  : Uri,
  clientSecret : 𝐵! Unit Nonce,
  code         : 𝐵! Unit Nonce

parsable structure AppResponse using Unit Nonce with discriminant app_response_disc := "app-response" where
  uri: Uri,
  code: HttpResponseCode,
  data: Option (𝐵! Unit Nonce),
  cookiePair: (Cookie × Cookie),
  refererPolicy: RefererPolicy,
  corr: 𝐵! Unit Nonce

parsable structure PageWithLink using Unit Nonce with discriminant page_with_link_disc := "page-with-link" where
  link: Uri

def rp_app_response(a fb: ℙ) : exchange Unit Nonce := λ n _ chan privInput st ↦ Atom.fromOption do
  let .App a' st := st | return default
  if a = a' ∧ chan = .ServerApp a then
    let {request, corr} <- do_parse privInput as ServerRequest
    let uri := request.uri
    let rpState <- do_parse st.appSpecific.val as RPAppState
    if uri.origin.host = a ∧ uri.path = loginPath ∧ request.method = .GET ∧ uri.protocol = .Https ∧ request.data.isNone then
      let sessionCookie := request.headers.cookies.find? (fun c => c.domain = a ∧ c.path = "/" ∧ c.isSecure)
      -- todo: how to add user to the cookie for labeling
      let sessionCookie := sessionCookie.getD (Cookie.mk a "/" (⟨BytesEq.nonce (Nonce.CookieVal a a), BytesEq.nonce_fail _⟩) none (some ()))
      let sessionToken: 𝐵! Unit Nonce := ⟨BytesEq.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩
      let cp : SessionCookie := (sessionCookie, sessionToken)
      let newState := ⟨serialize (RPAppState.mk (rpState.rpSessions.insert cp sessionToken) none), by simp⟩
      let fbUri := idpUri fb ⟨serialize (CodeReqParams.mk a (redirectUriOf a) sessionToken), by simp⟩
      let response: 𝐵 Unit Nonce := [!(); serialize uri, serialize HttpResponseCode.Ok, serialize cp,  corr]
      let priv_message: 𝐵 Unit Nonce := serialize (AppResponse.mk uri HttpResponseCode.Ok (some ⟨serialize (PageWithLink.mk fbUri), by simp⟩) (cp.1, cp.1) RefererPolicy.ROrigin corr)
      return {
        chan := .ServerApp a,
        priv_message,
        state := .App a { appSpecific := newState },
        events := []
      }
    else if uri.origin.host = a ∧ uri.path = callbackpath ∧ request.method = .GET ∧ uri.protocol = .Https then -- TODO:
      let params <- request.uri.params
      let {code, state} <- do_parse params.val as CodeResParams
      let some sessionCookie :=
        request.headers.cookies.find? (fun c => c.domain = a ∧ c.path = "/" ∧ c.isSecure)
        | return default
      let cp : SessionCookie := (sessionCookie, sessionCookie.value)
      if (rpState.rpSessions.lookup cp state).isSome then
        let tokenReq := tokenUri fb
          ⟨serialize (TokenReqParams.mk a (redirectUriOf a) ⟨symK (.ServerApp a), by simp⟩ code), by simp⟩
        let callCorr : 𝐵! Unit Nonce := ⟨BytesEq.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩
        -- TODO: how to model noneUri (with Option?) pain everywhere else...
        -- let call : NetworkHttpRequest := { sender := a, corr := callCorr, uri := tokenReq, method := .GET, data := none }
        -- let pending := PendingTokenCall.mk corr callCorr cp state code
        -- let appSpecific : 𝐵! Unit Nonce :=
        --   ⟨serialize (RPAppState.mk rpState.rpSessions (pending :: rpState.tokenCalls)), by simp⟩
        return default

      return default
    else
      return default
  else return default

parsable structure NetworkHttpResponse using Unit Nonce with discriminant network_http_response_disc := "network-http-response" where
  origin : Origin,
  receiver: ℙ, -- mirror to sender in NetworkHttpRequest
  response: 𝐵! Unit Nonce

parsable structure HttpResponse using Unit Nonce with discriminant http_response_disc := "http-response" where
  code: HttpResponseCode,
  data: Option (𝐵! Unit Nonce),
  cookiePair: (Cookie × Cookie),
  refererPolicy: RefererPolicy
  -- TODO: xdrp: Option Unit

def server_response(a: ℙ) : exchange Unit Nonce := λ _ _ chan privInput st ↦ Atom.fromOption do
  let .Server a' st := st | return default
  if a = a' ∧ st.pending.isSome ∧ chan = .ServerApp a then
    let pending <- st.pending
    let appResponse <- do_parse privInput as AppResponse
    if (appResponse.corr = pending.serverCorr) ∧ (pending.uri = appResponse.uri) then
      let httpResponse : HttpResponse := { code := appResponse.code, data := appResponse.data, cookiePair := appResponse.cookiePair, refererPolicy := appResponse.refererPolicy }
      let httpResponse <- symEncB (⟨serialize httpResponse, by simp⟩) pending.corr
      let response: NetworkHttpResponse := { origin := appResponse.uri.origin, receiver := pending.browser, response := httpResponse }
      return {
        message := serialize response,
        state := .Server a { pending := none },
        events := [] -- TODO:
      }
    else
      return default
  else return default

parsable structure NewPageResponse using Unit Nonce with discriminant browser_response_disc := "new-page-response" where
  code: HttpResponseCode,
  page: 𝐵! Unit Nonce,
  data: Option (𝐵! Unit Nonce),
  corr: 𝐵! Unit Nonce


def browser_response(u b: ℙ) : exchange Unit Nonce := λ n input _ _ st ↦ Atom.fromOption do
  let .Browser u' b' st := st | return default
  if u = u' ∧ b = b' ∧ st.pending.isSome then
    let pending <- st.pending
    let networkResponse <- do_parse input as NetworkHttpResponse
    if networkResponse.receiver = b ∧ networkResponse.origin = pending.uri.origin then
      let httpResponse: 𝐵 Unit Nonce <- symDec networkResponse.response pending.serverCorr -- TODO: is this enough to correlate requests?
      let httpResponse <- do_parse httpResponse as HttpResponse
      let newPageId := ⟨BytesEq.nonce (Nonce.Page u b n), BytesEq.nonce_fail _⟩
      let newPage := PageEntry.mk newPageId networkResponse.origin pending.uri.path pending.uri httpResponse.refererPolicy
      let newState := .Browser u b
        { pending := none, cookies := (st.cookies.insert networkResponse.origin httpResponse.cookiePair.1.path httpResponse.cookiePair.1).insert networkResponse.origin httpResponse.cookiePair.2.path httpResponse.cookiePair.2,
          pages := st.pages.insert newPage }
      return {
        state := newState,
        chan := .Browser u b,
        priv_message := serialize (NewPageResponse.mk httpResponse.code newPageId httpResponse.data pending.corr),
        events := [] -- TODO:
      }
    else return default
  else return default

parsable structure PageClick using Unit Nonce with discriminant page_click_disc := "page-click" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  uri  : Uri,
  method : String

def user_receives_new_page (u b: ℙ) : exchange Unit Nonce := λ n _ chan privInput st ↦ Atom.fromOption do
  let .User u' st := st | return default
  if u = u' ∧ st.pending.isSome ∧ chan = .Browser u b then
    let pending <- st.pending
    let newPageResponse <- do_parse privInput as NewPageResponse
    if pending.corr = newPageResponse.corr then
      let newPageId := newPageResponse.page
      let pageData <- newPageResponse.data
      let loginPage <- do_parse (pageData.val) as PageWithLink
      let pageClick : PageClick := { corr := ⟨BytesEq.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩, p := newPageId, uri := loginPage.link, method := "GET" }
      return {
        state := .User u { pending := none },
        chan := .Browser u b,
        priv_message := serialize pageClick,
        events := [] -- TODO:
      }
    else return default
  else return default

def idp_app_response(a: ℙ) : exchange Unit Nonce := λ n _ chan privInput st ↦ Atom.fromOption do
  let .App a' st := st | return default
  if a = a' ∧ chan = .ServerApp a then
    let {request, corr} <- do_parse privInput as ServerRequest
    let uri := request.uri
    if uri.protocol = .Https ∧ uri.origin.host = a ∧ uri.path = oauthpath ∧ request.method = .GET ∧  request.data.isNone then

      return default
    else if uri.origin.host = a ∧ uri.path = tokenpath ∧ request.method = .POST ∧ uri.protocol = .Https then
      return default
    else
      return default
  else return default

end protocol
